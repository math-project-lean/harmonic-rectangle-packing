import Lean
import Lean.Replay

/-!
Standalone inspection, outside the proof. Only the standard library and
Mathlib are supplied to the initial kernel during replay. Each checked local
declaration is compared with the stored signature and body. The reachability
walk follows both types and values, including theorem and opaque values.
-/

open Lean

namespace P30Audit

def readUnit (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let mut fs := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName file
    if ← f.pathExists then fs := fs.push f
  let some (data, _) := (← readModuleDataParts fs).back?
    | throw <| IO.userError s!"missing data for {m}"
  return data

def library (n : Name) : Bool :=
  [`Init, `Lean, `Std, `Mathlib].any (fun p => p.isPrefixOf n)

def requireType (ker : Kernel.Environment) (n ty : Name) : IO Unit := do
  let some t := ker.find? n | throw <| IO.userError s!"absent theorem {n}"
  unless t.type == mkConst ty && t.levelParams.isEmpty && t.isTheorem do
    throw <| IO.userError s!"incorrect type {n}"
  IO.println s!"TYPE {n} : {ty}"

def walk (ker : Kernel.Environment) (starts : List Name)
    (extra : Std.HashMap Name ConstantInfo := {}) : IO Unit := do
  let mut todo := starts
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := extra[n]? <|> ker.find? n | throw <| IO.userError s!"unresolved dependency {n}"
    if let .axiomInfo _ := ci then
      axioms := axioms.insert n
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"disallowed axiom {n}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  IO.println s!"REACHABLE {seen.size} AXIOMS {axioms.toArray}"

abbrev Consts := Std.HashMap Name ConstantInfo

def compare (ker : Kernel.Environment) (cs : Consts) : IO Unit := do
  for (_, ci) in cs do
    unless ci.isUnsafe || ci.isPartial do
      let some after := ker.find? ci.name
        | throw <| IO.userError s!"not in kernel {ci.name}"
      unless after.type == ci.type && after.levelParams == ci.levelParams do
        throw <| IO.userError s!"changed signature {ci.name}"
      unless after.value? true == ci.value? true do
        throw <| IO.userError s!"changed value {ci.name}"

def replayOne (ker : Kernel.Environment) (m : Name) (cs : Consts) : IO Kernel.Environment := do
  let t ← IO.monoMsNow
  let next ← ker.replay cs
  compare next cs
  IO.println s!"replayed {m} {cs.size} declarations {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  return next

/-- Each independent child is replayed against the checked common environment.
No other child is in that environment. -/
def replayChildren (ker : Kernel.Environment) (mods : Array Name) (tables : Array Consts)
    (start stop stride : Nat) : IO Unit := do
  for i in [start:stop] do
    if (i-start) % stride == 0 then
      let _ ← replayOne ker mods[i]! tables[i]!

/-- Recheck the common parents, then independent units, then their consumer.
Only after every child passes are its stored declarations imported for the
consumer. Compare *all* of these types, level parameters and values before
checking the consuming module. Serial mode never reimports local objects. -/
def replayGraph (imports : Array Import) (mods : Array Name) (tables : Array Consts)
    (units : Array ModuleData) (parallel : Bool) : IO Kernel.Environment := do
  let initial ← importModules imports {} (trustLevel := 0)
  let mut ker := initial.toKernelEnv
  let last := min (mods.findIdx (· == `P30Answer)) (mods.size-1)
  let mut needed : NameSet := {}
  for data in units.extract 0 last do
    for d in data.imports do needed := needed.insert d.module
  let mut split := 0
  for i in [:last] do
    if needed.contains mods[i]! then split := i+1
  if !parallel || split+1 ≥ last then
    for m in mods, cs in tables do ker ← replayOne ker m cs
    return ker
  IO.println s!"REPLAY GRAPH {split} common, {last-split} independent, {mods.size-last} final"
  for i in [:split] do ker ← replayOne ker mods[i]! tables[i]!
  let workers := min 5 (last-split)
  let base := ker
  let tasks ← (Array.range workers).mapM fun j =>
    IO.asTask (replayChildren base mods tables (split+j) last workers)
  for task in tasks do
    match task.get with
    | .ok _ => pure ()
    | .error e => throw e
  let checked := mods.extract 0 last
  let shared ← importModules (checked.map fun m => {module := m}) {} (trustLevel := 0)
  let joined := shared.toKernelEnv
  for i in [:last] do compare joined tables[i]!
  IO.println s!"ALL {last} PARENT SIGNATURES AND VALUES MATCH"
  let mut result := joined
  for i in [last:mods.size] do
    result ← replayOne result mods[i]! tables[i]!
  return result


def inspect (modules : Array Name) (replay parallel : Bool) : IO Unit := do
  let mut done : NameSet := {}
  let mut imports : Array Import := #[]
  let mut ext : NameSet := {}
  let mut units : Array ModuleData := #[]
  for m in modules do
    unless m.toString.startsWith "P30" && !done.contains m do
      throw <| IO.userError s!"unexpected unit {m}"
    let data ← readUnit m
    for d in data.imports do
      if library d.module then
        if !ext.contains d.module then
          imports := imports.push {module := d.module}
          ext := ext.insert d.module
      else if !done.contains d.module then
        throw <| IO.userError s!"missing parent {d.module} of {m}"
    done := done.insert m
    units := units.push data
  IO.println s!"BEGIN modules {modules.size} external imports {imports.size} replay {replay}"
  (← IO.getStdout).flush
  let mut tables : Array Consts := #[]
  let mut total : Nat := 0
  let mut skipped := #[]
  let mut helpers : Std.HashMap Name ConstantInfo := {}
  let mut vals : Nat := 0
  let mut thms : Nat := 0
  let mut starts := []
  for m in modules, data in units do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Lean can emit a partial executable companion for a safe recursive definition.
        -- Check the compiler's naming convention, signature, universes and parent.
        let paired := data.constants.any fun p =>
          !p.isUnsafe && !p.isPartial &&
          Compiler.mkUnsafeRecName p.name == ci.name && p.type == ci.type &&
          p.levelParams == ci.levelParams
        unless ci.isPartial && !ci.isUnsafe && paired do
          throw <| IO.userError s!"unexpected unchecked declaration {ci.name}"
        let some v := ci.value? true | throw <| IO.userError s!"absent body {ci.name}"
        if v.hasMVar || v.hasLooseBVars || v.hasFVar then
          throw <| IO.userError s!"open companion body {ci.name}"
        helpers := helpers.insert ci.name ci
        skipped := skipped.push ci.name
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"local axiom {ci.name} in {m}"
      if ci.isTheorem then thms := thms + 1
      if cs.contains ci.name then throw <| IO.userError s!"duplicate key {ci.name}"
      cs := cs.insert ci.name ci
    tables := tables.push cs
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        if ci.hasValue true then vals := vals + 1
        starts := ci.name :: starts
    total := total + data.constants.size
  let ker ← if replay then replayGraph imports modules tables units parallel else do
    let env ← importModules (modules.map (fun m => {module := m : Import})) {} (trustLevel := 0)
    pure env.toKernelEnv
  for m in modules, cs in tables do
    compare ker cs
    IO.println s!"ok {m} {cs.size} declarations"
    (← IO.getStdout).flush
  IO.println s!"DECLARATIONS {total} THEOREMS {thms} CHECKED {total-skipped.size} VALUES {vals}"
  IO.println s!"LOCAL_AXIOMS 0 PAIRED_COMPILER_RECURSIONS {skipped.size} {skipped}"
  if done.contains `P30Answer then
    requireType ker `P30.Evidence.answer `HarmonicPacking.UnitSquareQuestion
    requireType ker `HarmonicPacking.unit_square_packing `HarmonicPacking.UnitSquareQuestion
    requireType ker `HarmonicPacking.one_based_packing `HarmonicPacking.GeometricConclusion
    walk ker [`HarmonicPacking.unit_square_packing, `HarmonicPacking.one_based_packing]
  if done.contains `P30Angle then
    let some theoremInfo := ker.find? `Mathoverflow34145.rectangles_pack_unit_square
      | throw <| IO.userError "missing configuration theorem"
    let some bridge := ker.find? `Mathoverflow34145.Bridge.of_packing
      | throw <| IO.userError "missing configuration bridge"
    let .forallE _ src goal _ := bridge.type
      | throw <| IO.userError "bad bridge signature"
    unless src == mkConst `HarmonicPacking.UnitSquareQuestion && theoremInfo.isTheorem &&
        theoremInfo.levelParams.isEmpty && theoremInfo.type == goal && !goal.hasLooseBVars do
      throw <| IO.userError "unexpected configuration statement"
    IO.println "TYPE Mathoverflow34145.rectangles_pack_unit_square : closed configuration goal"
    walk ker [`Mathoverflow34145.rectangles_pack_unit_square]
  IO.println "TYPE_AND_VALUE_CLOSURE"
  walk ker starts
  IO.println "COMPILER_COMPANION_CLOSURE (syntax only)"
  walk ker skipped.toList helpers
  IO.println (if replay then "KERNEL PASS" else "INSPECTION PASS")

end P30Audit

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mode :: names := args | throw <| IO.userError "specify mode and modules"
  unless (mode == "replay" || mode == "inspect" || mode == "serial") && !names.isEmpty do
    throw <| IO.userError "use replay, serial or inspect followed by the local modules in dependency order"
  P30Audit.inspect (names.toArray.map String.toName) (mode != "inspect") (mode == "replay")
  return 0


import Lean
import Lean.Replay

/-! The arguments are local modules in dependency order. External library
imports are shared. No native plugin is loaded for the replay. -/
open Lean

def project (n : Name) := n == "HarmonicPacking".toName || ("HR".toName).isPrefixOf n

def readUnit (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let mut fs := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName file
    if ← f.pathExists then fs := fs.push f
  let units ← readModuleDataParts fs
  let some (data, _) := units.back? | throw <| IO.userError s!"Empty data for {m}"
  return data

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules := args.toArray.map String.toName
  unless modules.size > 0 do throw <| IO.userError "Supply local modules in dependency order"
  let mut done : NameSet := {}
  let mut imports : Array Import := #[]
  let mut ext : NameSet := {}
  let mut units : Array ModuleData := #[]
  for m in modules do
    unless project m && !done.contains m do throw <| IO.userError s!"Unexpected module {m}"
    let data ← readUnit m
    for d in data.imports do
      if project d.module then
        unless done.contains d.module do throw <| IO.userError s!"Missing {d.module} before {m}"
      else if !ext.contains d.module then
        imports := imports.push {module := d.module}
        ext := ext.insert d.module
    done := done.insert m
    units := units.push data
  IO.println s!"Reviewing {modules.size} local modules against {imports.size} external imports"
  let base ← importModules imports {} (trustLevel := 0)
  let mut ker := base.toKernelEnv
  let mut total : Nat := 0
  let mut skipped := #[]
  let mut axioms := #[]
  let mut thms : Nat := 0
  for m in modules, data in units do
    let start ← IO.monoMsNow
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Lean emits a partial executable companion for a safe recursive definition.
        -- Require precisely the compiler's own name and the same type, in this module.
        let paired := data.constants.any fun parent =>
          !parent.isUnsafe && !parent.isPartial &&
          Compiler.mkUnsafeRecName parent.name == ci.name && parent.type == ci.type &&
          parent.levelParams == ci.levelParams
        unless ci.isPartial && !ci.isUnsafe && paired do
          throw <| IO.userError s!"Unexpected unverified declaration {ci.name}"
        skipped := skipped.push ci.name
      if let .axiomInfo _ := ci then
        axioms := axioms.push ci.name
        unless m == "HR.Evaluated".toName do
          throw <| IO.userError s!"Unexpected project axiom {ci.name} in {m}"
      if let .thmInfo _ := ci then thms := thms+1
      cs := cs.insert ci.name ci
    ker ← ker.replay cs
    for ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        let some after := ker.find? ci.name
          | throw <| IO.userError s!"Absent after replay {ci.name}"
        unless after.type == ci.type && after.levelParams == ci.levelParams do
          throw <| IO.userError s!"Signature mismatch {ci.name}"
    total := total + data.constants.size
    IO.println s!"ok {m} {data.constants.size} declarations {(← IO.monoMsNow)-start} ms"
    (← IO.getStdout).flush
  let n := if done.contains "HR.Evaluated".toName then 1 else 0
  unless axioms.size == n do throw <| IO.userError s!"Unexpected axiom count {axioms.size}"
  IO.println s!"DECLARATIONS {total} THEOREMS {thms} REPLAYED {total-skipped.size}"
  IO.println s!"LOCAL_AXIOMS {axioms}"
  IO.println s!"PAIRED_COMPILER_RECURSIONS {skipped.size} {skipped}"
  IO.println "KERNEL PASS"
  return 0


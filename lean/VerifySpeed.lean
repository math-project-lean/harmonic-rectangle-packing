import HR.Runtime
open HR.Fixed
set_option maxHeartbeats 0
set_option Elab.async false
def benchmark : IO Unit := do
  let t0 ← IO.monoMsNow
  for k in [16, 27, 39, 45] do
    let xs := Witness.commands.take k
    let r := Frame.run Witness.coeffs.toArray xs (Frame.start Input.P Input.waiting)
    let f ← match r with
    | none => throw (IO.userError "failed")
    | some f => pure f
    IO.println s!"{k} {f.index} {f.held.size} {f.store.tally.r} elapsed_ms {(← IO.monoMsNow)-t0}"
#eval benchmark

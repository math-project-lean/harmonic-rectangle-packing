import HR.Runtime

/-! Sole compiler-trusted step. It evaluates the concrete, closed schedule.
The verifier and its soundness theorem have no dependency on this file.
For a compiled evaluation use evaluate.py as described in the project notes. -/
namespace HR.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem schedule_accepted : checkSchedule Witness.commands = true := by
  native_decide

#print axioms schedule_accepted
end HR.Fixed

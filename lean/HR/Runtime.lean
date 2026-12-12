import HR.Execute
import HR.Input
import HR.Witness

/-! Pure computational entry point. This module deliberately imports
only the executable Lean definitions and concrete input. -/
namespace HR.Fixed

def checkSchedule (ks : List Instruction) : Bool :=
  replay Input.P Input.waiting Witness.coeffs.toArray ks

end HR.Fixed

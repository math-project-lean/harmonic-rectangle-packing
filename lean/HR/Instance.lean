import HR.FrameProof
import HR.Input
import HR.Start
import HR.Witness

/-! The explicit finite computation. Both concrete inputs are closed terms.
No variable hypotheses are used for the first 1,999 tiles. -/
namespace HR.Fixed

def checkInstance : Bool := replay Input.P Input.waiting Witness.coeffs.toArray Witness.commands

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem instance_seed (hc : checkInstance = true) : ∃ P A E, Seed P A E := by
  have hp : Input.P = HR.Start.P := by rfl
  have hw : Input.waiting = HR.Start.waiting := by rfl
  apply replay_sound (P := Input.P) (xs := Input.waiting)
    (tab := Witness.coeffs.toArray) (ks := Witness.commands) _ hc
  rw [hp,hw]
  exact HR.Start.start

#print axioms instance_seed
end HR.Fixed

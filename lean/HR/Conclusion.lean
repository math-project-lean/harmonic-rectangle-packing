import HR.Extension
import HR.Instance

/-! The original problem reduced to a single closed Boolean. This theorem
makes the computational obligation explicit, so acceptance and soundness
can be audited separately. -/
namespace HR

theorem of_checkInstance (hc : Fixed.checkInstance = true) :
    HarmonicPacking.UnitSquareQuestion := by
  obtain ⟨_,_,_,hs⟩ := Fixed.instance_seed hc
  exact hs.extend

#print axioms HR.of_checkInstance
#check HR.of_checkInstance
end HR

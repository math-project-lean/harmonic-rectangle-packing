import HR.Conclusion
import HR.Evaluated
import HR.Geometry

/-!
The unconditional conclusions. HR.Evaluated is the sole import using
native_decide, for the concrete finite evaluation. HR.Conclusion provides
the separate theorem with an explicit Boolean hypothesis and no such use.
-/
namespace HarmonicPacking

theorem unit_square_packing : UnitSquareQuestion :=
  HR.of_checkInstance HR.Fixed.schedule_accepted

theorem one_based_packing : GeometricConclusion :=
  geometric_of_packing unit_square_packing

#check unit_square_packing
#print axioms unit_square_packing
#check one_based_packing
#print axioms one_based_packing

end HarmonicPacking

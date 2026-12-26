import P30.Cascade

noncomputable section
namespace P30
open HR HR.Fixed Finset
set_option maxHeartbeats 1200000
structure Slice where
  n : ℕ
  h : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  sh : ℕ
  sw : ℕ
  rh : ℕ
  rw : ℕ

namespace Slice
variable (v : Slice)
def x := Vec.col v.n v.a 0 63
def y := Vec.col v.n v.b 0 61
def core : Slab := ⟨v.n,v.y.word,v.x.word⟩
def table := plainTable ⟨v.n,v.h,v.w⟩
  ((v.core.join ⟨v.n,v.sh,v.sw⟩).join ⟨v.n,v.rh,v.rw⟩)
def guard : Guard v.n :=
  let h := Vec.lo v.n v.h
  let w := Vec.lo v.n v.w
  let H := Vec.hi v.n v.h
  let W := Vec.hi v.n v.w
  v.x.le w ⊓ᵍ v.y.le h ⊓ᵍ
  hitPort true v.y v.y (w.sub v.x) (W.sub v.x) v.sh v.sw ⊓ᵍ
  hitPort false (h.sub v.y) (H.sub v.y) w W v.rh v.rw

def test := v.guard.test
theorem valid (ok : v.test = true) : v.table.Valid := by
  apply plainValid
  have j (x y) : pins (Slab.join x y) = pins x + pins y := Slab.eval_join _ _ _
  rw [j,j,core,pins_def,pins_def,pins_def,pins_def,
    ←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  apply Certified.sum
  intro i hi
  have hu := mem_range.mp hi
  obtain ⟨h1,h2,h3,h4⟩ := v.guard.sound ok _ hu
  have a : port (cell v.sh i) (cell v.sw i) =
      Rect.ordered ((side (cell v.w i)).sub (Side.exact (v.x.read i))) (Side.exact (v.y.read i)) := h3
  have b : port (cell v.rh i) (cell v.rw i) =
      Rect.mk ((side (cell v.h i)).sub (Side.exact (v.y.read i))) (side (cell v.w i)) := h4
  rw [a,b,v.x.rep _ hu,v.y.rep _ hu,port,
    Fields.exactSide ((v.x.bound i hu).trans (by decide : 2^63<2^80)),
    Fields.exactSide ((v.y.bound i hu).trans (by decide : 2^61<2^80))]
  exact slice_room (port_possible _ _) h1 h2
#print axioms valid
end Slice
end P30

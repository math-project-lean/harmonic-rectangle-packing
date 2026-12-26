import P30.Table

/-! A column of exact one-tile cuts, with the new free rectangles on
the upper side and at the end of the shelf. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

theorem enclosure {a z : ℕ} (h : 0<a) (lo : z*a≤Q) (hi : Q≤(z+1)*a) :
    (Side.enclosed z).Holds (1/(a:ℝ)) := by
  have hp : (0:ℝ)<a := by exact_mod_cast h
  simp only [Side.Holds,Side.enclosed,←mul_div_assoc,mul_one]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

structure Cut where
  n : ℕ
  h : ℕ
  w : ℕ
  id : ℕ
  width : ℕ
  height : ℕ
  topH : ℕ
  topW : ℕ
  outH : ℕ
  outW : ℕ

namespace Cut
variable (x : Cut)
def a := Vec.col x.n x.id 0 33
def o := Vec.num x.n 1
def e := x.a.add x.o
def z := Vec.col x.n x.width 0 70
def y := Vec.col x.n x.height 0 70
def Z := x.z.add x.o
def Y := x.y.add x.o
def table : Sheet where
  src := ⟨x.n,x.h,x.w⟩
  dst := Slab.join ⟨x.n,x.topH,x.topW⟩ ⟨x.n,x.outH,x.outW⟩
  beginAt := .one x.n x.a.word
  endAt := .one x.n x.e.word

def guard (last : Bool) : Guard x.n :=
  let h := Vec.lo x.n x.h
  let w := Vec.lo x.n x.w
  let H := Vec.hi x.n x.h
  let W := Vec.hi x.n x.w
  let q := Vec.num x.n Q
  x.o.le x.a ⊓ᵍ (x.z.mul x.a).le q ⊓ᵍ q.le (x.Z.mul x.a) ⊓ᵍ
  (x.y.mul x.e).le q ⊓ᵍ q.le (x.Y.mul x.e) ⊓ᵍ x.Z.le w ⊓ᵍ x.Y.le h ⊓ᵍ
  hitPort true (h.sub x.Y) (H.sub x.y) x.z x.Z x.topH x.topW ⊓ᵍ
  hitPort last h H (w.sub x.Z) (W.sub x.z) x.outH x.outW

def test (last : Bool) := (x.guard last).test

set_option maxHeartbeats 1600000 in
theorem item (last : Bool) (ok : x.test last = true) (i) (hi : i<x.n) :
    Certified (signal (port (cell x.topH i) (cell x.topW i)) +
      signal (port (cell x.outH i) (cell x.outW i)) -
      signal (port (cell x.h i) (cell x.w i)) +
      (endpoint (x.a.read i) - endpoint (x.e.read i))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := (x.guard last).sound ok i hi
  let z := Side.enclosed (x.z.read i)
  let y := Side.enclosed (x.y.read i)
  have h0 : 0 < x.a.read i := h1
  have hw : z.Holds (HR.tile (x.a.read i)).w := enclosure h0 h2 h3
  have hh : y.Holds (HR.tile (x.a.read i)).h := by
    simp only [HR.tile]
    simpa only [Nat.cast_add,Nat.cast_one] using
      (enclosure (a:=x.a.read i+1) (z:=x.y.read i) (by omega) h4 h5)
  have e1 : port (cell x.topH i) (cell x.topW i) =
      Rect.ordered z ((side (cell x.h i)).sub y) := h8
  have e2 : port (cell x.outH i) (cell x.outW i) =
      closeEnd last (side (cell x.h i)) ((side (cell x.w i)).sub z) := by
    cases last <;> exact h9
  rw [e1,e2]
  exact cut_job (port_possible _ _) h0 hw hh h6 h7 last

theorem valid {last : Bool} (ok : x.test last = true) : x.table.Valid := by
  have p := Certified.sum (range x.n) _ (fun i hi => x.item last ok i (mem_range.mp hi))
  simp only [sum_add_distrib,sum_sub_distrib] at p
  unfold Sheet.Valid Sheet.entry
  simp only [table,ends_def]
  simp only [pins,bills,billed,rent_zero,fee_zero,Slab.eval_empty,Slab.eval_join,sub_self,
    add_zero]
  exact p
#print axioms valid
end Cut
end P30

import P30.Table

/-! Terminal auxiliary rectangles, including those cut into several
parallel pieces before entering the auxiliary collection. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Waste where
  n : ℕ
  h : ℕ
  w : ℕ
  count : ℕ

namespace Waste
variable (x : Waste)
def amount := Vec.col x.n x.count 0 6
def payR := x.amount.mul (Vec.hi x.n x.w)
def payS := Vec.hi x.n x.h
def table (r s : ℕ) : Sheet where
  src := ⟨x.n,x.h,x.w⟩
  costR := r
  costS := s

def guard := x.payS.le (x.amount.factor ticks) ⊓ᵍ x.payS.le (Vec.hi x.n x.w)
def test (r s : ℕ) : Bool :=
  Nat.ble x.n (2^18) && x.guard.test &&
  Nat.beq (x.payR.total 18) r && Nat.beq (x.payS.total 18) s

theorem valid {r s : ℕ} (ok : x.test r s = true) : (x.table r s).Valid := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨hn,hg⟩,rfl⟩,rfl⟩ := ok
  change x.n ≤ 2^18 at hn
  have h (i) (hi : i ∈ range x.n) :
      Certified (-signal (port (cell x.h i) (cell x.w i)) +
        billed (x.payR.read i) (x.payS.read i)) := by
    have he := x.guard.sound hg _ (mem_range.mp hi)
    have u := terminal (port (cell x.h i) (cell x.w i)) (k:=x.amount.read i) (x:=x.payR.read i)
        (port_possible _ _) he.1 le_rfl he.2
    simp only [record,listed_zero,zero_sub,listed_one,visits_zero,add_zero] at u
    exact u
  have p := Certified.sum (range x.n) _ h
  simp only [sum_add_distrib,sum_neg_distrib,sum_billed] at p
  unfold Sheet.Valid Sheet.entry
  simp only [table,pins_def,Vec.total_eq _ _ hn]
  simpa only [pins,ends,bills,Slab.eval_empty,sub_self,zero_sub,add_zero] using p
#print axioms valid
end Waste
end P30

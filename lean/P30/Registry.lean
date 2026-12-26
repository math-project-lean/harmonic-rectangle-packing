import P30.Close
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Intervals

/-! An additive interface for verification. For each label n we credit the
difference between the values at n and n+1. Therefore a run of arbitrarily
many consecutive labels has a constant size receipt. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Test where
  ports : Rect → ℝ
  boundary : ℕ → ℝ
  coord : ℕ

abbrev Entry := Test → ℝ

def delta (t : Test) (n : ℕ) : ℝ := t.boundary n - t.boundary (n+1)
def listed (U : Ports) (t : Test) := (U.map t.ports).sum
def visits (N : Labels) (t : Test) := (N.map (delta t)).sum
def fee (c : Tax) (t : Test) := c t.coord
def endpoint (n : ℕ) (t : Test) := t.boundary n
def signal (q : Rect) (t : Test) := t.ports q

def record (U V : Ports) (N : Labels) (c : Tax) : Entry :=
  listed V - listed U + visits N + fee c
def ledger (D : Multiset Job) : Entry :=
  record (needs D) (returns D) (labels D) (price D)
def Certified (s : Entry) : Prop :=
  ∃ D : Multiset Job, (∀ j ∈ D, j.Valid) ∧ ledger D = s

@[simp] theorem listed_zero : listed 0 = 0 := by ext; simp [listed]
@[simp] theorem listed_one (q : Rect) : listed {q} = signal q := by ext; simp [listed,signal]
@[simp] theorem listed_add (U V : Ports) : listed (U+V) = listed U + listed V := by
  ext; simp [listed]
@[simp] theorem visits_zero : visits 0 = 0 := by ext; simp [visits]
@[simp] theorem visits_one (n : ℕ) : visits {n} = endpoint n - endpoint (n+1) := by
  ext; simp [visits,endpoint,delta]
@[simp] theorem visits_add (U V : Labels) : visits (U+V) = visits U + visits V := by
  ext; simp [visits]
@[simp] theorem fee_zero : fee 0 = 0 := rfl
@[simp] theorem fee_add (x y : Tax) : fee (x+y) = fee x + fee y := rfl

theorem visits_range (a b : ℕ) (hab : a ≤ b) :
    visits (Ico a b).val = endpoint a - endpoint b := by
  funext t
  change (∑ n ∈ Ico a b, (t.boundary n - t.boundary (n+1))) = t.boundary a - t.boundary b
  rw [sum_Ico_eq_sub _ hab]
  have H (k : ℕ) : (∑ n ∈ range k, (t.boundary n - t.boundary (n+1))) =
      t.boundary 0 - t.boundary k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [H,H]; ring

theorem ledger_add (D E : Multiset Job) : ledger (D+E) = ledger D + ledger E := by
  simp only [ledger,record,needs,returns,labels,price,Multiset.map_add,Multiset.sum_add,
    listed_add,visits_add,fee_add]
  abel

namespace Certified

theorem zero : Certified 0 := by
  refine ⟨0,by simp,?_⟩
  simp [ledger,record,needs,returns,labels,price]

theorem one (j : Job) (h : j.Valid) :
    Certified (record {j.src} j.dst j.tiles j.cost) := by
  exact ⟨{j},by simpa using h,by simp [ledger,needs,returns,labels,price]⟩

theorem add {x y : Entry} (h : Certified x) (g : Certified y) : Certified (x+y) := by
  obtain ⟨D,v,rfl⟩ := h
  obtain ⟨E,w,rfl⟩ := g
  exact ⟨D+E,fun i hi => (Multiset.mem_add.mp hi).elim (v i) (w i),ledger_add D E⟩

theorem sum {ι : Type*} (I : Finset ι) (f : ι → Entry)
    (h : ∀ i ∈ I, Certified (f i)) : Certified (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | @insert a I ha ih =>
    rw [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem congr {x y : Entry} (h : Certified x) (e : ∀ t, x t = y t) : Certified y :=
  funext e ▸ h

end Certified

private def atom {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a=b then 1 else 0

private theorem detect {α : Type*} [DecidableEq α] (a : α) (U : Multiset α) :
    (U.map (atom a)).sum = (U.count a:ℝ) := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons b U ih =>
    by_cases hb : a=b
    · subst b; simp [atom] at *; linarith
    · simp [atom,hb] at *; exact ih

private def initial (n i : ℕ) : ℝ := if i ≤ n then 1 else 0
private theorem detect_label (n : ℕ) (U : Labels) :
    visits U ⟨0,initial n,0⟩ = (U.count n:ℝ) := by
  have h : delta ⟨0,initial n,0⟩ = atom n := by
    funext i
    rcases lt_trichotomy i n with lt|eq|gt
    · simp [delta,atom,initial,lt.le,Nat.succ_le_of_lt lt,lt.ne']
    · subst i; simp [delta,atom,initial]
    · simp [delta,atom,initial,gt.ne,not_le.mpr gt,show ¬i+1≤n by omega]
  rw [visits,h,detect]

@[simp] private theorem visits_null (u : Rect → ℝ) (k) (N : Labels) :
    visits N ⟨u,0,k⟩ = 0 := by
  have hh : delta ⟨u,0,k⟩ = fun _ => 0 := by ext; simp [delta]
  simp [visits,hh]

theorem record_injective {U V S T : Ports} {N M : Labels} {c d : Tax}
    (e : record U V N c = record S T M d) :
    S + V = U + T ∧ N = M ∧ c = d := by
  have hcd : c = d := by
    funext i
    simpa [record,listed,fee] using congrFun e ⟨0,0,i⟩
  subst d
  refine ⟨Multiset.ext.mpr ?_,Multiset.ext.mpr ?_,rfl⟩
  · intro a
    have h := congrFun e ⟨atom a,0,0⟩
    simp only [record,Pi.add_apply,Pi.sub_apply,listed,detect,visits_null] at h
    rw [Multiset.count_add,Multiset.count_add]
    suffices ((S.count a:ℝ) + V.count a) = U.count a + T.count a by exact_mod_cast this
    linarith
  · intro n
    have h := congrFun e ⟨0,initial n,0⟩
    simp only [record,Pi.add_apply,Pi.sub_apply,listed,Pi.zero_apply,Multiset.sum_map_zero,
      detect_label] at h
    exact Nat.cast_injective (R:=ℝ) (by linarith : (N.count n:ℝ) = M.count n)

theorem Certified.out {U V : Ports} {N : Labels} {c : Tax} {B : Boxes}
    (h : Certified (record U V N c)) (hv : ∀ v ∈ V, 0 < (lowBox v).area)
    (hr : Multiset.Rel Rect.Holds U B) : Out B V N c := by
  obtain ⟨D,hd,e⟩ := h
  obtain ⟨bal,rfl,rfl⟩ := record_injective e
  exact assemble hd hv bal hr

#print axioms Certified.out
end P30

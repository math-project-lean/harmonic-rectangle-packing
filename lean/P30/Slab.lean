import P30.Vector
import P30.Route
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-! Concatenation and all prefixes. Every sum stays within one cell.
The bit bound also permits padding on either side of a table. -/
namespace P30
open Finset
variable {n x m y b k i : ℕ}

def cat (n x y : ℕ) := trim n x + up y n

theorem cat_low (y : ℕ) (hi : i<n) : cell (cat n x y) i = cell x i := by
  have hy : Rep n (up y n) (fun _ => 0) := fun _ h => cell_up_zero _ h
  simpa [cat] using ((trim_rep n x).add hy (fun j _ => by simpa using cell_bound x j)) i hi

theorem cat_high (n x y i : ℕ) : cell (cat n x y) (n+i) = cell y i := by
  have ht : trim n x < R^n := by rw [trim_eq];exact Nat.mod_lt _ (pow_pos Rpos _)
  rw [cat,up_eq,mul_comm y,cell,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (pow_pos Rpos n),Nat.div_eq_of_lt ht,zero_add];rfl

structure Slab where
  len : ℕ
  fst : ℕ
  snd : ℕ

namespace Slab

def empty : Slab := ⟨0,0,0⟩
def join (a d : Slab) : Slab := ⟨a.len+d.len,cat a.len a.fst d.fst,cat a.len a.snd d.snd⟩
def one (n x : ℕ) : Slab := ⟨n,x,0⟩

variable {α : Type*} [AddCommMonoid α]

def eval (f : ℕ → ℕ → α) (s : Slab) := block s.len s.fst s.snd f
theorem eval_empty (f : ℕ → ℕ → α) : eval f empty = 0 := by simp [eval,empty,block]
theorem eval_join (f : ℕ → ℕ → α) (a d : Slab) :
    eval f (join a d) = eval f a + eval f d := by
  simp only [eval,join,block,sum_range_add]
  congr 1
  · exact sum_congr rfl (fun i hi => by simp only [cat_low _ (mem_range.mp hi)])
  · simp only [cat_high]

def compare (k code : ℕ) (a d : Slab) :=
  Nat.beq a.len d.len && chg a.len k code a.fst a.snd d.fst d.snd

theorem eval_eq {a d : Slab} {code : ℕ} (f : ℕ → ℕ → α)
    (ok : compare k code a d = true) : eval f a = eval f d := by
  simp only [compare,Bool.and_eq_true,Nat.beq_eq] at ok
  unfold eval
  rw [←ok.1]
  exact chg_correct ok.2 f

end Slab

def partialSum (f : ℕ → ℕ) (k i : ℕ) :=
  ∑ j ∈ Ico (i+1-2^k) (i+1), f j

def scanAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let y := scanAux n k x
    y + trim n (up y (2^k))

variable {f : ℕ → ℕ}
private theorem partial_lt (hf : ∀ i<n, f i < 2^b) (k : ℕ) (hi : i < n) :
    partialSum f k i < 2^(b+k) := by
  unfold partialSum
  let s := Ico (i+1-2^k) (i+1)
  have hc : s.card ≤ 2^k := by have := Nat.two_pow_pos k;simp only [s,Nat.card_Ico];omega
  have hn : s.Nonempty := ⟨i,mem_Ico.mpr ⟨by have := Nat.two_pow_pos k;omega,by omega⟩⟩
  have h : (∑ j ∈ s, f j) < ∑ _j ∈ s, 2^b :=
    sum_lt_sum_of_nonempty hn (fun j hj => hf j (by have := (mem_Ico.mp hj).2;omega))
  rw [sum_const,smul_eq_mul] at h
  rw [add_comm b,pow_add]
  exact h.trans_le (Nat.mul_le_mul_right _ hc)

private theorem partial_step (f : ℕ → ℕ) (k i : ℕ) :
    partialSum f (k+1) i =
    partialSum f k i + if i < 2^k then 0 else partialSum f k (i-2^k) := by
  unfold partialSum
  rw [pow_succ]
  split
  next h => rw [Nat.sub_eq_zero_of_le (by omega : i+1≤2^k*2),Nat.sub_eq_zero_of_le h,add_zero]
  next h =>
    have := Nat.two_pow_pos k
    rw [show i-2^k+1 = i+1-2^k by omega,←Nat.sub_add_eq,←two_mul,mul_comm 2,
      add_comm (∑ j ∈ Ico (i+1-2^k) (i+1), f j),
      sum_Ico_consecutive _ (by omega) (by omega)]

theorem Rep.scan (h : Rep n x f) (hf : ∀ i<n, f i < 2^b) (hk : b+k ≤ 128) :
    Rep n (scanAux n k x) (partialSum f k) := by
  induction k with
  | zero =>
    apply h.ext
    intro i _
    simp [partialSum]
  | succ k ih =>
    have h0 := ih (by omega)
    let y := scanAux n k x
    have h1 : Rep n (trim n (up y (2^k))) (fun i =>
          if i < 2^k then 0 else partialSum f k (i-2^k)) := by
      apply (trim_rep n _).ext
      intro i hi
      split
      next a => exact cell_up_zero _ a
      next a => rw [cell_up _ (le_of_not_gt a)]; exact h0 _ ((Nat.sub_le _ _).trans_lt hi)
    rw [scanAux]
    exact (h0.add h1 (fun i hi => by
      rw [←partial_step]
      exact (partial_lt hf _ hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
        (show b+(k+1)≤bits from by unfold bits;omega)))).ext (fun i _ => (partial_step f k i).symm)

theorem scan_full (h : Rep n x f) (hf : ∀ i<n, f i < 2^b)
    (hk : b+k ≤ 128) (hn : n ≤ 2^k) :
    Rep n (scanAux n k x) (fun i => ∑ j ∈ range (i+1), f j) := by
  apply (h.scan hf hk).ext
  intro i hi
  rw [partialSum,Nat.sub_eq_zero_of_le (by omega : i+1≤2^k),Nat.Ico_zero_eq_range]

def totalWord (n k x : ℕ) :=
  if Nat.beq n 0 then 0 else (down (scanAux n k x) (n-1)) &&& (R-1)

theorem Rep.total (h : Rep n x f) (hf : ∀ i<n, f i < 2^b) (hk : b+k ≤ 128)
    (hn : n ≤ 2^k) : totalWord n k x = ∑ i ∈ range n, f i := by
  cases n with
  | zero => simp [totalWord]
  | succ n =>
    have h0 := scan_full h hf hk hn n (by omega)
    simp only [totalWord,show ¬(n+1).beq 0 = true from by rw [Nat.beq_eq];omega,
      Nat.add_sub_cancel, R, Nat.and_two_pow_sub_one_eq_mod]
    rw [cell_pow] at h0
    exact h0

def Vec.total (v : Vec n b) (k : ℕ) (_ : b+k ≤ 128 := by decide) := totalWord n k v.word
theorem Vec.total_eq (v : Vec n b) (hk : b+k ≤ 128) (hn : n≤2^k) :
    v.total k hk = ∑ i ∈ range n, v.read i := v.rep.total v.bound hk hn
end P30

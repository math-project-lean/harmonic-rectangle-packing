import P30.Aggregate

/-! A finite transport problem. A cell is a small table shared by one
source and one destination. On both sides a permutation witness is checked
against the concatenated tables. Their full sums agree by exchanging two
finite sums. There is no randomized fingerprint. -/
noncomputable section
namespace P30
open Finset

inductive Bank (α : Type)
  | leaf (x : α)
  | fork (k : ℕ) (small large : Bank α)

def Bank.atKey {α : Type} (i : ℕ) : Bank α → α
  | .leaf x => x
  | .fork k a b => if Nat.blt i k then a.atKey i else b.atKey i

abbrev Matrix := Bank (Bank Slab)

def glue (f : ℕ → Slab) : ℕ → ℕ → ℕ → Slab
  | 0,i,_ => f i
  | k+1,i,n =>
    if Nat.ble n 1 then f i else
    let m := n/2
    Slab.join (glue f k i m) (glue f k (i+m) (n-m))

def gather (f : ℕ → Slab) (n : ℕ) :=
  if Nat.beq n 0 then Slab.empty else glue f (n.log2+1) 0 n

abbrev Value := ℕ → ℕ → Entry
variable {k i n m : ℕ}

theorem glue_sum (v : Value) (f : ℕ → Slab) (hn : 0<n) (hk : n≤2^k) (i : ℕ) :
    Slab.eval v (glue f k i n) =
      ∑ j ∈ range n, Slab.eval v (f (i+j)) := by
  induction k generalizing i n with
  | zero =>
    rw [pow_zero] at hk
    rw [show n=1 by omega,glue,sum_range_one,add_zero]
  | succ k ih =>
    rw [glue]
    split
    next e =>
      rw [Nat.ble_eq] at e
      rw [show n=1 by omega,sum_range_one,add_zero]
    next e =>
      rw [Nat.ble_eq] at e
      rw [pow_succ] at hk
      rw [Slab.eval_join,ih (by omega) (by omega),ih (by omega) (by omega)]
      have h := sum_range_add (fun j => Slab.eval v (f (i+j))) (n/2) (n-n/2)
      rw [Nat.add_sub_cancel' (by omega : n/2 ≤ n)] at h
      simpa only [add_assoc] using h.symm

theorem gather_sum (v : Value) (f : ℕ → Slab) (n : ℕ) :
    Slab.eval v (gather f n) = ∑ i ∈ range n, Slab.eval v (f i) := by
  rw [gather]
  split
  next h => rw [Nat.beq_eq.mp h,Slab.eval_empty,range_zero,sum_empty]
  next h =>
    rw [Nat.beq_eq] at h
    rw [glue_sum v _ (by omega) (Nat.lt_log2_self.le : n≤2^(n.log2+1))]
    simp only [zero_add]

structure Network where
  rows : ℕ
  cols : ℕ
  data : Matrix

namespace Network
variable (a : Network)
def get (i j : ℕ) := (a.data.atKey i).atKey j
def row (i : ℕ) := gather (a.get i) a.cols
def col (j : ℕ) := gather (fun i => a.get i j) a.rows

theorem balance (v : Value) :
    ∑ i ∈ range a.rows, Slab.eval v (a.row i) =
    ∑ j ∈ range a.cols, Slab.eval v (a.col j) := by
  simp only [row,col,gather_sum]
  rw [sum_comm]
end Network

def Aligned (v : Value) (f : ℕ → Slab) (i n : ℕ) (e : Entry) :=
  e = ∑ j ∈ range n, Slab.eval v (f (i+j))

namespace Aligned
variable {v : Value} {f : ℕ → Slab} {x y : Entry} {s : Slab}

theorem start {code : ℕ} (h : Slab.compare k code s (f i) = true) :
    Aligned v f i 1 (Slab.eval v s) := by
  rw [Aligned,sum_range_one,add_zero]
  exact Slab.eval_eq v h

theorem empty (h : Nat.beq s.len 0 = true) : Aligned v f i 0 (Slab.eval v s) := by
  simp [Aligned,Slab.eval,block,Nat.beq_eq.mp h]

theorem add (h : Aligned v f i n x) (g : Aligned v f (i+n) m y) :
    Aligned v f i (n+m) (x+y) := by
  unfold Aligned at *
  rw [h,g,sum_range_add]
  simp only [add_assoc]

theorem all {a : Network} (h : Aligned v a.row 0 a.rows x) (g : Aligned v a.col 0 a.cols y) :
    x=y := by
  simp only [Aligned,zero_add] at h g
  exact h.trans ((a.balance v).trans g.symm)

theorem closed {code d : ℕ} (h : Slab.compare k code (f i) (.one n d) = true)
    (e : Grouped.test n d = true) : Aligned signFee f i 1 0 := by
  rw [Aligned,sum_range_one,add_zero,Slab.eval_eq _ h]
  exact (Grouped.exact_sum e).symm

theorem zeros (h : Aligned v f i n 0) (g : Aligned v f (i+n) m 0) :
    Aligned v f i (n+m) 0 := by rw [←zero_add (0:Entry)]; exact h.add g
end Aligned

inductive Lane | src | dst | start | stop | plus | minus
namespace Lane
def value : Lane → Value
  | src | dst => signPort
  | start | stop => signEnd
  | plus | minus => signFee
def get (l : Lane) (s : Sheet) :=
  match l with
  | src => s.src
  | dst => s.dst
  | start => s.beginAt
  | stop => s.endAt
  | plus => s.plus
  | minus => s.minus
def Agrees (l : Lane) (f : ℕ → Slab) (i n : ℕ) (w : Sheet) :=
  Aligned l.value f i n (Slab.eval l.value (l.get w))
variable (l : Lane) {f : ℕ → Slab} {w z : Sheet}

theorem merge (h : l.Agrees f i n w) (g : l.Agrees f (i+n) m z) :
    l.Agrees f i (n+m) (w.join z) := by
  have e : l.get (w.join z) = (l.get w).join (l.get z) := by cases l <;> rfl
  rw [Agrees,e,Slab.eval_join]
  exact Aligned.add h g

theorem route {code : ℕ} (h : Slab.compare k code (l.get w) (f i) = true) :
    l.Agrees f i 1 w := Aligned.start h
theorem skip (h : Nat.beq (l.get w).len 0 = true) : l.Agrees f i 0 w := Aligned.empty h
end Lane
#print axioms Network.balance
end P30

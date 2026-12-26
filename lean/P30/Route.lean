import P30.Switch

/-! A witness for an arbitrary reordering is a sequence of disjoint
exchange masks. The two columns undergo exactly the same permutation. -/
namespace P30
open Finset

def selector (n code bit : ℕ) := (code >>> bit) &&& ones n

theorem selector_bits (n code bit : ℕ) : bitsOnly n (selector n code bit) := by
  intro i hi
  rw [selector,cell_and,rep_ones n i hi]
  exact Nat.and_le_right

def pathOK (n code : ℕ) : ℕ → ℕ → Bool
| 0,_ => true
| k+1,s =>
    admissible n (2^s) (selector n code (2*s)) &&
    admissible n (2^s) (selector n code (2*s+1)) &&
    pathOK n code k (s+1)

def pathAux (n code : ℕ) : ℕ → ℕ → ℕ → ℕ
| 0,_,x => x
| k+1,s,x =>
    let t := stage (selector n code (2*s)) (2^s) x
    let u := pathAux n code k (s+1) t
    stage (selector n code (2*s+1)) (2^s) u

def path (n code k x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0 else pathAux n code k 0 x

def chg (n k code x y u v : ℕ) : Bool :=
  pathOK n code k 0 &&
  Nat.beq (path n code k x) u && Nat.beq (path n code k y) v

variable {α : Type*} [AddCommMonoid α] {k n d h x y u v m s : ℕ}

def block (n x y : ℕ) (f : ℕ → ℕ → α) := ∑ i ∈ range n, f (cell x i) (cell y i)

theorem block_stage (x y : ℕ) (f : ℕ → ℕ → α) (ok : admissible n d m = true)
    (hb : bitsOnly n m) :
    block n (stage m d x) (stage m d y) f = block n x y f := by
  refine Eq.trans ?_ (sum_route (fun i => f (cell x i) (cell y i)) ok hb)
  apply Finset.sum_congr rfl
  intro i hi
  rw [cell_stage _ ok hb (mem_range.mp hi),cell_stage _ ok hb (mem_range.mp hi)]

theorem block_path_aux (f : ℕ → ℕ → α) (ok : pathOK n h k s = true) :
    block n (pathAux n h k s x) (pathAux n h k s y) f = block n x y f := by
  induction k generalizing s x y with
  | zero => rfl
  | succ k ih =>
    rw [pathOK,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [pathAux,pathAux,block_stage _ _ f ok.1.2 (selector_bits _ _ _),ih ok.2,
      block_stage _ _ f ok.1.1 (selector_bits _ _ _)]

theorem path_aux_zero (n h k s : ℕ) : pathAux n h k s 0 = 0 := by
  have hz (m d) : stage m d 0 = 0 := by simp [stage,toggle,up,down]
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [pathAux,hz,ih,hz]

theorem path_eq (n h k x) : path n h k x = pathAux n h k 0 x := by
  rw [path]
  split
  next e => rw [Nat.beq_eq.mp e,path_aux_zero]
  next => rfl

theorem chg_correct (ok : chg n k h x y u v = true) (f : ℕ → ℕ → α) :
    block n x y f = block n u v f := by
  simp only [chg,Bool.and_eq_true,Nat.beq_eq,path_eq] at ok
  rw [←ok.2,←ok.1.2]
  exact (block_path_aux f ok.1.1).symm

#print axioms chg_correct
end P30

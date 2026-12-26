import P30.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A stage of disjoint exchanges of equally spaced cells. The exchange
mask is untrusted. A separate test rules out overlapping switches and
exchanges through the end of the word. -/
namespace P30
open Finset
variable {n m i d x y k : ℕ}

def up (x d : ℕ) := x <<< (bits*d)
def down (x d : ℕ) := x >>> (bits*d)

theorem up_eq (x d : ℕ) : up x d = x * R^d := by
  rw [up,Nat.shiftLeft_eq,pow_mul]; rfl
theorem down_eq (x d : ℕ) : down x d = x / R^d := by
  rw [down,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
@[simp] theorem cell_down (x d i : ℕ) : cell (down x d) i = cell x (i+d) := by
  rw [down_eq,cell,Nat.div_div_eq_div_mul,←pow_add,add_comm d]; rfl
theorem cell_up (x : ℕ) (hi : d ≤ i) : cell (up x d) i = cell x (i-d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [up_eq,cell,pow_add,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos Rpos d),
    Nat.add_sub_cancel_left]
  rfl
theorem cell_up_zero (x : ℕ) (hi : i < d) : cell (up x d) i = 0 := by
  have hd : R^(i+1) ∣ up x d := by
    rw [up_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
  obtain ⟨v,hv⟩ := hd
  rw [cell,hv,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos Rpos i),Nat.mul_mod_right]

theorem cell_zero_above (hi : n ≤ i) (hx : x < up 1 n) : cell x i = 0 := by
  rw [up_eq,one_mul] at hx
  have hb := hx.trans_le (Nat.pow_le_pow_right Rpos hi)
  rw [cell,Nat.div_eq_of_lt hb,Nat.zero_mod]

def switches (m d : ℕ) : Bool :=
  Nat.beq (m &&& up m d) 0

def admissible (n d m : ℕ) : Bool :=
  switches m d && Nat.blt (up m d) (up 1 n)

def routeIndex (m d i : ℕ) : ℕ :=
  if cell m i = 1 then i+d else if cell (up m d) i = 1 then i-d else i

def toggle (m d x : ℕ) : ℕ :=
  ((x ^^^ down x d) &&& (up m 1 - m))

def stage (m d x : ℕ) : ℕ :=
  let t := toggle m d x
  x ^^^ t ^^^ up t d

def bitsOnly (n m : ℕ) := ∀ i < n, cell m i ≤ 1

private theorem clear (ok : admissible n d m = true) (i : ℕ) :
    cell m i &&& cell (up m d) i = 0 := by
  simp only [admissible,switches,Bool.and_eq_true,Nat.beq_eq] at ok
  rw [←cell_and,ok.1]; simp [cell]

private theorem lt_end (ok : admissible n d m = true) (ha : cell m i = 1) :
    i+d < n := by
  apply lt_of_not_ge
  intro hie
  simp only [admissible,Bool.and_eq_true,Nat.blt_eq] at ok
  have h : up m d < up 1 n := ok.2
  have z := cell_zero_above hie h
  rw [cell_up m (Nat.le_add_left d i),Nat.add_sub_cancel,ha] at z
  contradiction

private theorem lo_away (ok : admissible n d m = true) (h : bitsOnly n m) (hi : i<n)
    (ha : cell (up m d) i = 1) : cell m i = 0 := by
  have x := clear ok i
  rw [ha,Nat.and_one_is_mod] at x
  have y := h i hi
  omega

private theorem past (hb : cell (up m d) i = 1) : d ≤ i := by
  by_contra! h
  rw [cell_up_zero _ h] at hb
  contradiction

theorem routeIndex_ok (ok : admissible n d m = true) (h : bitsOnly n m) (hi : i<n) :
    routeIndex m d i < n ∧ routeIndex m d (routeIndex m d i) = i := by
  by_cases ha : cell m i = 1
  · have hb : cell (up m d) (i+d) = 1 := by
      rw [cell_up _ (Nat.le_add_left _ _),Nat.add_sub_cancel,ha]
    have hx := lt_end ok ha
    have hc := lo_away ok h hx hb
    rw [show routeIndex m d i = i+d by simp [routeIndex,ha]]
    exact ⟨hx,by simp [routeIndex,hc,hb]⟩
  by_cases hb : cell (up m d) i = 1
  · have hd := past hb
    have hc : cell m (i-d) = 1 := by rw [←cell_up _ hd,hb]
    rw [show routeIndex m d i = i-d by simp [routeIndex,ha,hb]]
    exact ⟨by omega,by simp [routeIndex,hc,Nat.sub_add_cancel hd]⟩
  simp [routeIndex,ha,hb,hi]

theorem mask_full (h : bitsOnly n m) :
    Rep n (up m 1-m) (fun i => cell m i * (R-1)) := by
  rw [up_eq,pow_one,←show m*(R-1)=m*R-m by rw [Nat.mul_sub,mul_one]]
  refine (Rep.id n m).scale _ ?_
  intro i hi
  exact (Nat.mul_le_mul_right (R-1) (h i hi)).trans_lt (by
    rw [one_mul]; exact Nat.sub_lt Rpos Nat.one_pos)

theorem toggle_cell (x d : ℕ) (h : bitsOnly n m) (hi : i<n) :
    cell (toggle m d x) i = if cell m i = 1 then cell x i ^^^ cell x (i+d) else 0 := by
  rw [toggle,cell_and,mask_full h i hi]
  dsimp only
  split
  next e =>
    rw [e,one_mul,show R=2^bits from rfl,
      Nat.and_two_pow_sub_one_of_lt_two_pow (cell_bound _ _),cell_xor,cell_down]
  next e =>
    have u : cell m i = 0 := by have := h i hi; omega
    simp [u]

theorem cell_stage (x : ℕ) (ok : admissible n d m = true) (h : bitsOnly n m)
    (hi : i<n) : cell (stage m d x) i = cell x (routeIndex m d i) := by
  rw [stage,cell_xor,cell_xor,toggle_cell x d h hi,routeIndex]
  by_cases hs : d ≤ i
  · rw [cell_up _ hs,toggle_cell _ _ h (show i-d<n by omega),Nat.sub_add_cancel hs,
        cell_up _ hs]
    by_cases e : cell m (i-d)=1
    · have a := lo_away ok h hi (show cell (up m d) i=1 by rw [cell_up _ hs,e])
      simp [a,e,←Nat.xor_assoc,Nat.xor_comm (cell x (i-d)) (cell x i)]
    · by_cases b : cell m i=1 <;> simp [b,e,←Nat.xor_assoc]
  · rw [cell_up_zero _ (lt_of_not_ge hs),cell_up_zero _ (lt_of_not_ge hs)]
    by_cases b : cell m i=1 <;> simp [b,←Nat.xor_assoc]

theorem sum_route {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (ok : admissible n d m = true) (h : bitsOnly n m) :
    (∑ i ∈ range n, f (routeIndex m d i)) = ∑ i ∈ range n, f i := by
  apply sum_bij' (fun i _ => routeIndex m d i) (fun i _ => routeIndex m d i)
  · exact fun _ hi => mem_range.mpr (routeIndex_ok ok h (mem_range.mp hi)).1
  · exact fun _ hi => mem_range.mpr (routeIndex_ok ok h (mem_range.mp hi)).1
  · exact fun _ hi => (routeIndex_ok ok h (mem_range.mp hi)).2
  · exact fun _ hi => (routeIndex_ok ok h (mem_range.mp hi)).2
  · intros; rfl
end P30

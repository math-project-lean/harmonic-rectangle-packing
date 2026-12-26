import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
A word is an ordinary unbounded natural number. All of the arithmetic below
is interpreted by the Lean kernel. A proof about a word gives an inequality
at every index, including the first and the last. Bits above the requested
length are immaterial, except when using truncated subtraction.
-/
namespace P30
def bits : ℕ := 128
def R : ℕ := 2^bits
theorem Rpos : 0 < R := by decide
theorem Rlarge : 2 ≤ R := by decide
def cell (x i : ℕ) := x / R^i % R
def Rep (n x : ℕ) (f : ℕ → ℕ) := ∀ i, i < n → cell x i = f i

variable {n m x y c i : ℕ} {f g : ℕ → ℕ}

theorem cell_bound (x i : ℕ) : cell x i < R := Nat.mod_lt _ Rpos
theorem cell_pow (x i : ℕ) : cell x i = (x >>> (bits*i)) % 2^bits := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem cell_and (x y i : ℕ) : cell (x &&& y) i = cell x i &&& cell y i := by
  simp only [cell_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
theorem cell_or (x y i : ℕ) : cell (x ||| y) i = cell x i ||| cell y i := by
  simp only [cell_pow, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]
theorem cell_xor (x y i : ℕ) : cell (x ^^^ y) i = cell x i ^^^ cell y i := by
  simp only [cell_pow, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem Rep.bound (h : Rep n x f) (hi : i < n) : f i < R :=
  h i hi ▸ cell_bound x i

theorem Rep.restrict (h : Rep n x f) (hm : m ≤ n) : Rep m x f :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

theorem Rep.ext (h : Rep n x f) (e : ∀ i < n, f i = g i) : Rep n x g :=
  fun i hi => (h i hi).trans (e i hi)

theorem Rep.id (n x : ℕ) : Rep n x (cell x) := fun _ _ => rfl
theorem Rep.zero (n : ℕ) : Rep n 0 (fun _ => 0) := by
  intro i _; simp [cell]
theorem Rep.band (h : Rep n x f) (h' : Rep n y g) :
    Rep n (x &&& y) (fun i => f i &&& g i) := by
  intro i hi; rw [cell_and,h _ hi,h' _ hi]
theorem Rep.bor (h : Rep n x f) (h' : Rep n y g) :
    Rep n (x ||| y) (fun i => f i ||| g i) := by
  intro i hi; rw [cell_or,h _ hi,h' _ hi]
theorem Rep.bxor (h : Rep n x f) (h' : Rep n y g) :
    Rep n (x ^^^ y) (fun i => f i ^^^ g i) := by
  intro i hi; rw [cell_xor,h _ hi,h' _ hi]

private theorem carry_add (u : Rep n x f) (v : Rep n y g)
    (ok : ∀ i < n, f i + g i < R) (hi : i ≤ n) :
    x % R^i + y % R^i < R^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hi' : i < n := hi
    have hp := ih hi'.le
    have hu : x / R^i % R = f i := u i hi'
    have hv : y / R^i % R = g i := v i hi'
    rw [Nat.mod_pow_succ,Nat.mod_pow_succ,hu,hv,pow_succ]
    calc
      _ = (x % R^i + y % R^i) + R^i*(f i + g i) := by ring
      _ < R^i * (f i + g i + 1) := by
        rw [Nat.mul_add _ _ 1,Nat.mul_one,Nat.add_comm (R^i*(f i+g i))]
        exact Nat.add_lt_add_right hp _
      _ ≤ R^i * R := Nat.mul_le_mul_left _ (ok i hi')

theorem Rep.add (u : Rep n x f) (v : Rep n y g)
    (ok : ∀ i < n, f i + g i < R) : Rep n (x+y) (fun i => f i + g i) := by
  intro i hi
  have h := carry_add u v ok hi.le
  have hu : x / R^i % R = f i := u i hi
  have hv : y / R^i % R = g i := v i hi
  rw [cell, Nat.add_div (pow_pos Rpos i), ite_eq_right (Nat.not_le.mpr h), Nat.add_zero,
      Nat.add_mod,hu,hv,Nat.mod_eq_of_lt (ok i hi)]

private theorem carry_mul (u : Rep n x f) (ok : ∀ i < n, f i * c < R)
    (hi : i ≤ n) : x % R^i * c < R^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hi' : i < n := hi
    have hp := ih hi'.le
    have hu : x / R^i % R = f i := u i hi'
    rw [Nat.mod_pow_succ,hu,pow_succ,Nat.add_mul,Nat.mul_assoc]
    calc
      _ < R^i * (f i * c + 1) := by
        rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (R^i*_)]
        exact Nat.add_lt_add_right hp _
      _ ≤ R^i * R := Nat.mul_le_mul_left _ (ok i hi')

theorem Rep.scale (u : Rep n x f) (c : ℕ) (ok : ∀ i < n, f i * c < R) :
    Rep n (x*c) (fun i => f i*c) := by
  intro i hi
  have h := carry_mul u ok hi.le
  have he : x*c / R^i = (x / R^i) * c := by
    have hx : x*c = x % R^i * c + R^i * (x / R^i * c) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    rw [hx, Nat.add_mul_div_left _ _ (pow_pos Rpos _),Nat.div_eq_of_lt h,Nat.zero_add]
  have hu : x / R^i % R = f i := u i hi
  rw [cell,he,Nat.mul_mod,hu,Nat.mul_mod_mod, Nat.mod_eq_of_lt (ok i hi)]

private theorem borrow (u : Rep n x f) (v : Rep n y g) (ok : ∀ i < n, g i ≤ f i)
    (hi : i ≤ n) : y % R^i ≤ x % R^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hi' : i < n := hi
    have hu : x / R^i % R = f i := u i hi'
    have hv : y / R^i % R = g i := v i hi'
    rw [Nat.mod_pow_succ,Nat.mod_pow_succ,hu,hv]
    exact Nat.add_le_add (ih hi'.le) (Nat.mul_le_mul_left _ (ok i hi'))

theorem Rep.sub (u : Rep n x f) (v : Rep n y g) (le : y ≤ x)
    (ok : ∀ i < n, g i ≤ f i) : Rep n (x-y) (fun i => f i - g i) := by
  intro i hi
  have h := borrow u v ok hi.le
  have hp := pow_pos Rpos i
  have hq : y / R^i ≤ x / R^i := Nat.div_le_div_right le
  have hd : (x-y) / R^i = (x / R^i - y / R^i) := by
    have he : x - y = (x % R^i - y % R^i) + R^i * (x / R^i - y / R^i) := by
      rw [Nat.mul_sub]
      have hq' := Nat.mul_le_mul_left (R^i) hq
      have hx := Nat.mod_add_div x (R^i)
      have hy := Nat.mod_add_div y (R^i)
      omega
    rw [he,Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt
      ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ hp)),Nat.zero_add]
  have hu : x / R^i % R = f i := u i hi
  have hv : y / R^i % R = g i := v i hi
  have he : x / R^i - y / R^i = f i - g i + R * (x / R^i / R - y / R^i / R) := by
    rw [Nat.mul_sub]
    have hq' := Nat.mul_le_mul_left R (Nat.div_le_div_right (c:=R) hq)
    have hx := Nat.mod_add_div (x / R^i) R
    have hy := Nat.mod_add_div (y / R^i) R
    have := ok i hi
    omega
  rw [cell,hd,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    ((Nat.sub_le _ _).trans_lt (u.bound hi))]

end P30


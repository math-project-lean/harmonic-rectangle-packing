import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace HR.Spectrum

noncomputable section

def J : ℕ := 45000
def T : ℝ := 1 / (2 : ℝ)^33
def B : ℝ := (J : ℝ)^3 / (2 : ℝ)^33
def b (j : ℕ) : ℝ := B / (j : ℝ)^3

def x (ell : ℕ) : ℝ := b (ell + 16)
def z (ell : ℕ) : ℝ := b ell
def delta (ell : ℕ) : ℝ := z ell - x ell
def L (ell : ℕ) : ℝ := 48 / ((ell : ℝ) + 15)

def InSpectrum (ell k : ℕ) : Prop :=
  9 * B ≤ z ell * (k : ℝ)^4 ∧ x ell * (k : ℝ)^4 ≤ 60.11 * B

def fractionalCost (ell k : ℕ) : ℝ :=
  (1.004 * delta ell / b k + 1.002 * b k) / 16

def roundingCost (q : ℕ) : ℝ := 58 * 1.002 * 16 * b q

private theorem cutoff_le {n : ℕ} (hn : J ≤ n) : (45000 : ℝ) ≤ n := by
  change 45000 ≤ n at hn
  exact_mod_cast hn

private theorem cutoff_pos {n : ℕ} (hn : J ≤ n) : 0 < (n : ℝ) :=
  lt_of_lt_of_le (by norm_num) (cutoff_le hn)

private theorem B_pos : 0 < B := by
  norm_num [B, J]

private theorem x_pos (ell : ℕ) : 0 < x ell := by
  unfold x b
  exact div_pos B_pos (by positivity)

private theorem L_pos (ell : ℕ) : 0 < L ell := by
  unfold L
  positivity

/-- The root-free form of the spectrum endpoints in (9). -/
theorem spectrum_iff_fourth_power {ell k : ℕ} (hell : J ≤ ell) :
    InSpectrum ell k ↔
      9 * (ell : ℝ)^3 ≤ (k : ℝ)^4 ∧
      (k : ℝ)^4 ≤ 60.11 * ((ell : ℝ) + 16)^3 := by
  have he := cutoff_pos hell
  have hp : 0 < (ell : ℝ)^3 := by positivity
  have hp' : 0 < ((ell : ℝ) + 16)^3 := by positivity
  unfold InSpectrum z x b
  push_cast
  have hlow : 9 * B * (ell : ℝ)^3 = B * (9 * (ell : ℝ)^3) := by ring
  have hupp : 60.11 * B * ((ell : ℝ) + 16)^3 = B * (60.11 * ((ell : ℝ) + 16)^3) := by
    ring
  simp only [div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp', hlow, hupp,
    mul_le_mul_iff_right₀ B_pos]

private theorem height_ratio {ell : ℕ} (hell : J ≤ ell) :
    0.9989 * z ell ≤ x ell := by
  have hbase := cutoff_le hell
  have he := cutoff_pos hell
  have hp : 0 < (ell : ℝ)^3 := by positivity
  have hp' : 0 < ((ell : ℝ) + 16)^3 := by positivity
  have hlinear : (ell : ℝ) + 16 ≤ (1 + 16 / 45000) * (ell : ℝ) := by
    linarith
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (ell : ℝ) + 16) hlinear 3
  have hscaled : 0.9989 * ((ell : ℝ) + 16)^3 ≤ (ell : ℝ)^3 := by
    calc
      _ ≤ 0.9989 * ((1 + 16 / 45000) * (ell : ℝ))^3 :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = (0.9989 * (1 + 16 / 45000)^3) * (ell : ℝ)^3 := by ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (by norm_num : (0.9989 : ℝ) * (1 + 16 / 45000)^3 ≤ 1) hp.le
  unfold x z b
  push_cast
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp hp').2
  calc
    0.9989 * B * ((ell : ℝ) + 16)^3 = B * (0.9989 * ((ell : ℝ) + 16)^3) := by ring
    _ ≤ B * (ell : ℝ)^3 := mul_le_mul_of_nonneg_left hscaled B_pos.le

private theorem delta_le {ell : ℕ} (hell : J ≤ ell) :
    delta ell ≤ 1.0007 * x ell * L ell := by
  have hj := cutoff_le hell
  have he := cutoff_pos hell
  have hshift : 0 < (ell : ℝ) + 16 := by positivity
  have hwidth : 0 < (ell : ℝ) + 15 := by positivity
  have hInv : 1 / (ell : ℝ) ≤ 1 / 45000 :=
    (div_le_div_iff₀ he (by norm_num)).2 (by simpa using hj)
  have hpoly : (1 + 15 * (1 / (ell : ℝ))) *
        (1 + 16 * (1 / (ell : ℝ)) + (256 / 3) * (1 / (ell : ℝ))^2) ≤ 1.0007 := by
    calc
      _ ≤ (1 + 15 * (1 / (45000 : ℝ))) *
            (1 + 16 * (1 / (45000 : ℝ)) + (256 / 3) * (1 / (45000 : ℝ))^2) := by
        gcongr
      _ ≤ _ := by norm_num
  have hfactor : delta ell =
        x ell * L ell * ((1 + 15 * (1 / (ell : ℝ))) *
          (1 + 16 * (1 / (ell : ℝ)) + (256 / 3) * (1 / (ell : ℝ))^2)) := by
    unfold delta z x b L
    push_cast
    field_simp [he.ne', hshift.ne', hwidth.ne']
    ring
  rw [hfactor, show (1.0007 : ℝ) * x ell * L ell = x ell * L ell * 1.0007 by ring]
  exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg (x_pos ell).le (L_pos ell).le)

private theorem successor_fourth {n : ℕ} (hn : J ≤ n) :
    ((n : ℝ) + 1)^4 ≤ 1.0001 * (n : ℝ)^4 := by
  have hj := cutoff_le hn
  have hlinear : (n : ℝ) + 1 ≤ (1 + 1 / 45000) * (n : ℝ) := by linarith
  calc
    _ ≤ ((1 + 1 / 45000) * (n : ℝ))^4 :=
      pow_le_pow_left₀ (by positivity) hlinear 4
    _ = (1 + 1 / 45000)^4 * (n : ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

-- A window's lower endpoint gives a quadratic upper bound for its output index.
private theorem window_index_bound {ell k : ℕ} (hell : J ≤ ell) (hk : J ≤ k)
    (hs : InSpectrum ell k) :
    (ell : ℝ) + 15 ≤ 770015 * ((k : ℝ) / 45000)^2 := by
  let a : ℝ := (k : ℝ) / 45000
  have ha : 1 ≤ a := (le_div_iff₀ (by norm_num)).2 (by simpa using cutoff_le hk)
  have ha0 : 0 ≤ a := by linarith
  have ha2 : 1 ≤ a^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ha 2
  have h46 : a^4 ≤ a^6 := by
    calc
      a^4 = a^4 * 1 := by ring
      _ ≤ a^4 * a^2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
      _ = a^6 := by ring
  have hspec := (spectrum_iff_fourth_power hell).1 hs
  have hcubes : (ell : ℝ)^3 ≤ (770000 * a^2)^3 := by
    calc
      _ ≤ (k : ℝ)^4 / 9 := by linarith [hspec.1]
      _ = ((45000 : ℝ)^4 / 9) * a^4 := by dsimp [a]; ring
      _ ≤ (770000 : ℝ)^3 * a^4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (770000 : ℝ)^3 * a^6 := mul_le_mul_of_nonneg_left h46 (by norm_num)
      _ = _ := by ring
  have hlen : (ell : ℝ) ≤ 770000 * a^2 :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hcubes
  change (ell : ℝ) + 15 ≤ 770015 * a^2
  linarith

private theorem window_scale {ell k : ℕ} (hell : J ≤ ell) (hk : J ≤ k)
    (hs : InSpectrum ell k) :
    1 / ((k : ℝ) / 45000)^2 ≤ (770015 / 48) * L ell := by
  have hkpos := cutoff_pos hk
  have hbound := window_index_bound hell hk hs
  calc
    _ ≤ 770015 / ((ell : ℝ) + 15) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hbound)
    _ = _ := by unfold L; ring

private theorem cube_sum_le {K : Finset ℕ} {m n : ℕ}
    (hmn : m ≤ n) (hK : ∀ k ∈ K, m ≤ k ∧ k ≤ n) :
    ∑ k ∈ K, (k : ℝ)^3 ≤ (((n : ℝ) + 1)^4 - (m : ℝ)^4) / 4 := by
  have hsub : K ⊆ Finset.Icc m n := fun k hk => Finset.mem_Icc.2 (hK k hk)
  calc
    _ ≤ ∑ k ∈ Finset.Icc m n, (k : ℝ)^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ k ∈ Finset.Icc m n, (((k + 1 : ℕ) : ℝ)^4 - (k : ℝ)^4) / 4 := by
      apply Finset.sum_le_sum
      intro k _
      have hk : 0 ≤ (k : ℝ) := by positivity
      have hk3 : 0 ≤ (k : ℝ)^3 := by positivity
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
    _ = _ := by
      rw [← Finset.sum_div]
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun t : ℝ => t / 4) (Finset.sum_Icc_sub hmn (fun i : ℕ => (i : ℝ)^4))


private theorem inverse_cube_sum_le {K : Finset ℕ} {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hK : ∀ k ∈ K, m ≤ k ∧ k ≤ n) :
    ∑ k ∈ K, 1 / (k : ℝ)^3 ≤ 1 / (2 * ((m : ℝ) - 1)^2) := by
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) - 1)^2
  have hsub : K ⊆ Finset.Icc m n := fun k hk => Finset.mem_Icc.2 (hK k hk)
  calc
    _ ≤ ∑ k ∈ Finset.Icc m n, 1 / (k : ℝ)^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ k ∈ Finset.Icc m n, ((-f (k + 1)) - (-f k)) / 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hmk := (Finset.mem_Icc.1 hk).1
      have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
      have hk0 : 0 < (k : ℝ) := by linarith
      have hkm1 : 0 < (k : ℝ) - 1 := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp [hk0.ne', hkm1.ne']
      nlinarith
    _ = ((-f (n + 1)) - (-f m)) / 2 := by
      rw [← Finset.sum_div]
      exact congrArg (fun t : ℝ => t / 2) (Finset.sum_Icc_sub hmn (fun i => -f i))
    _ ≤ f m / 2 := by
      have hfn : 0 ≤ f (n + 1) := by dsimp [f]; positivity
      linarith
    _ = _ := by
      dsimp [f]
      rw [div_div, mul_comm (((m : ℝ) - 1)^2) 2]

/-- The cubic contribution, with the bound in (10). -/
theorem cubic_charge {ell : ℕ} (hell : J ≤ ell) (K : Finset ℕ)
    (hK : ∀ k ∈ K, J ≤ k ∧ InSpectrum ell k) :
    ∑ k ∈ K, (1.004 * delta ell / b k) / 16 ≤ 0.803 * L ell := by
  by_cases hne : K.Nonempty
  · let m := K.min' hne
    let n := K.max' hne
    have hm : m ∈ K := Finset.min'_mem K hne
    have hn : n ∈ K := Finset.max'_mem K hne
    have hinterval : ∀ k ∈ K, m ≤ k ∧ k ≤ n :=
      fun k hk => ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
    have hsum := cube_sum_le (hinterval n hn).1 hinterval
    have hupper : x ell * ((n : ℝ) + 1)^4 ≤ 60.11 * 1.0001 * B := by
      calc
        _ ≤ x ell * (1.0001 * (n : ℝ)^4) :=
          mul_le_mul_of_nonneg_left (successor_fourth (hK n hn).1) (x_pos ell).le
        _ = 1.0001 * (x ell * (n : ℝ)^4) := by ring
        _ ≤ 1.0001 * (60.11 * B) :=
          mul_le_mul_of_nonneg_left (hK n hn).2.2 (by norm_num)
        _ = _ := by ring
    have hlower : 9 * 0.9989 * B ≤ x ell * (m : ℝ)^4 := by
      calc
        _ = 0.9989 * (9 * B) := by ring
        _ ≤ 0.9989 * (z ell * (m : ℝ)^4) :=
          mul_le_mul_of_nonneg_left (hK m hm).2.1 (by norm_num)
        _ = (0.9989 * z ell) * (m : ℝ)^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (height_ratio hell) (by positivity)
    let S : ℝ := ∑ k ∈ K, (k : ℝ)^3
    have hS : 0 ≤ S := Finset.sum_nonneg (by intros; positivity)
    have hweighted : x ell * S ≤ ((60.11 * 1.0001 - 9 * 0.9989) * B) / 4 := by
      calc
        _ ≤ x ell * ((((n : ℝ) + 1)^4 - (m : ℝ)^4) / 4) :=
          mul_le_mul_of_nonneg_left hsum (x_pos ell).le
        _ = (x ell * ((n : ℝ) + 1)^4 - x ell * (m : ℝ)^4) / 4 := by ring
        _ ≤ _ := by linarith
    calc
      _ = (1.004 * delta ell / (16 * B)) * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkp := cutoff_pos (hK k hk).1
        unfold b
        field_simp [B_pos.ne', hkp.ne']
      _ ≤ (1.004 * (1.0007 * x ell * L ell) / (16 * B)) * S := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (delta_le hell) (by norm_num))
            (by have := B_pos; positivity)) hS
      _ = (1.004 * 1.0007 * L ell / (16 * B)) * (x ell * S) := by ring
      _ ≤ (1.004 * 1.0007 * L ell / (16 * B)) *
            (((60.11 * 1.0001 - 9 * 0.9989) * B) / 4) :=
        mul_le_mul_of_nonneg_left hweighted (by have := B_pos; have := L_pos ell; positivity)
      _ = (1.004 * 1.0007 * (60.11 * 1.0001 - 9 * 0.9989) / 64) * L ell := by
        field_simp [B_pos.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (L_pos ell).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have := L_pos ell
    positivity

/-- The inverse-cube contribution, with the bound in (11). -/
theorem height_charge {ell : ℕ} (hell : J ≤ ell) (K : Finset ℕ)
    (hK : ∀ k ∈ K, J ≤ k ∧ InSpectrum ell k) :
    ∑ k ∈ K, (1.002 * b k) / 16 ≤ 0.0027 * L ell := by
  by_cases hne : K.Nonempty
  · let m := K.min' hne
    let n := K.max' hne
    have hm : m ∈ K := Finset.min'_mem K hne
    have hn : n ∈ K := Finset.max'_mem K hne
    have hinterval : ∀ k ∈ K, m ≤ k ∧ k ≤ n :=
      fun k hk => ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
    have hm₂ : 2 ≤ m := (by decide : 2 ≤ J).trans (hK m hm).1
    have hsum := inverse_cube_sum_le hm₂ (hinterval n hn).1 hinterval
    let a : ℝ := (m : ℝ) / 45000
    have ha : 1 ≤ a :=
      (le_div_iff₀ (by norm_num)).2 (by simpa using cutoff_le (hK m hm).1)
    have haPos : 0 < a := by linarith
    have hexpr : (m : ℝ) = 45000 * a := by dsimp [a]; ring
    have hminus : 44999 * a ≤ (m : ℝ) - 1 := by linarith
    have hden : 2 * (44999 * a)^2 ≤ 2 * ((m : ℝ) - 1)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hminus 2) (by norm_num)
    have hcoef : 0 ≤ 1.002 * B / 16 := by have := B_pos; positivity
    calc
      _ = (1.002 * B / 16) * ∑ k ∈ K, 1 / (k : ℝ)^3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold b
        ring
      _ ≤ (1.002 * B / 16) * (1 / (2 * ((m : ℝ) - 1)^2)) :=
        mul_le_mul_of_nonneg_left hsum hcoef
      _ ≤ (1.002 * B / 16) * (1 / (2 * (44999 * a)^2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) hcoef
      _ = (1.002 * B / (32 * (44999 : ℝ)^2)) * (1 / a^2) := by
        field_simp [haPos.ne']
        ring
      _ ≤ (1.002 * B / (32 * (44999 : ℝ)^2)) * ((770015 / 48) * L ell) :=
        mul_le_mul_of_nonneg_left (window_scale hell (hK m hm).1 (hK m hm).2)
          (by have := B_pos; positivity)
      _ = (1.002 * B / (32 * (44999 : ℝ)^2) * (770015 / 48)) * L ell := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [B, J]) (L_pos ell).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have := L_pos ell
    positivity

theorem fractional_charge {ell : ℕ} (hell : J ≤ ell) (K : Finset ℕ)
    (hK : ∀ k ∈ K, J ≤ k ∧ InSpectrum ell k) :
    ∑ k ∈ K, fractionalCost ell k ≤ 0.8057 * L ell := by
  unfold fractionalCost
  simp only [add_div, Finset.sum_add_distrib]
  linarith [cubic_charge hell K hK, height_charge hell K hK]


private theorem stage_height_le {q k : ℕ} (hq : 0 < (q : ℝ)) (hk : J ≤ k)
    (hlink : (k : ℝ) ≤ 1.0201 * (q : ℝ) + 19) :
    b q ≤ 1.065 * b k := by
  have hkpos := cutoff_pos hk
  have hj := cutoff_le hk
  have hlinear : (1 - 19 / 45000) * (k : ℝ) ≤ 1.0201 * (q : ℝ) := by linarith
  have hcube : ((1 - 19 / 45000) * (k : ℝ))^3 ≤ (1.0201 * (q : ℝ))^3 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hkpos.le) hlinear 3
  have hscaled : (k : ℝ)^3 ≤ 1.065 * (q : ℝ)^3 := by
    calc
      _ = (1 / (1 - 19 / 45000)^3) * ((1 - 19 / 45000) * (k : ℝ))^3 := by ring
      _ ≤ (1 / (1 - 19 / 45000)^3) * (1.0201 * (q : ℝ))^3 :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = ((1.0201 : ℝ)^3 / (1 - 19 / 45000)^3) * (q : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold b
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ B * (1.065 * (q : ℝ)^3) := mul_le_mul_of_nonneg_left hscaled B_pos.le
    _ = _ := by ring

private theorem stage_cap {ell k q : ℕ} (hell : J ≤ ell) (hk : J ≤ k)
    (hs : InSpectrum ell k) (hq : 0 < (q : ℝ))
    (hlink : (k : ℝ) ≤ 1.0201 * (q : ℝ) + 19) :
    b q ≤ 1.065 * T * (770015 / 48) * L ell := by
  let a : ℝ := (k : ℝ) / 45000
  have hkpos := cutoff_pos hk
  have ha : 1 ≤ a :=
    (le_div_iff₀ (by norm_num)).2 (by simpa using cutoff_le hk)
  have haPos : 0 < a := by linarith
  have hainv : 1 / a^3 ≤ 1 / a^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show a^3 = a^2 * a from pow_succ a 2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ a^2)
  have hT : 0 ≤ 1.065 * T := by unfold T; positivity
  calc
    _ ≤ 1.065 * b k := stage_height_le hq hk hlink
    _ = (1.065 * T) * (1 / a^3) := by
      dsimp [a]
      unfold b B T
      norm_num [J]
      field_simp [hkpos.ne']
      norm_num
    _ ≤ (1.065 * T) * (1 / a^2) := mul_le_mul_of_nonneg_left hainv hT
    _ ≤ (1.065 * T) * ((770015 / 48) * L ell) :=
      mul_le_mul_of_nonneg_left (window_scale hell hk hs) hT
    _ = _ := by ring

private theorem stage_geometric {p q : ℕ} (hp : 0 < (p : ℝ))
    (hstep : 1.02 * (p : ℝ) ≤ (q : ℝ)) :
    b q ≤ (1 / (1.02 : ℝ)^3) * b p := by
  have hp' : 0 < 1.02 * (p : ℝ) := by positivity
  unfold b
  calc
    _ ≤ B / (1.02 * (p : ℝ))^3 :=
      div_le_div_of_nonneg_left B_pos.le (by positivity)
        (pow_le_pow_left₀ hp'.le hstep 3)
    _ = _ := by field_simp [hp.ne']

-- Removing the first stage reduces the uniform cap by one geometric factor.
private theorem geometric_sum_le (f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (R : Finset ℕ) (hstep : ∀ i ∈ R, ∀ j ∈ R, i < j → f j ≤ a * f i)
    (C : ℝ) (hC : 0 ≤ C) (hcap : ∀ i ∈ R, f i ≤ C) :
    ∑ i ∈ R, f i ≤ C / (1 - a) := by
  have hden : 0 < 1 - a := sub_pos.mpr ha'
  refine Finset.strongInductionOn
    (p := fun S =>
      (∀ i ∈ S, ∀ j ∈ S, i < j → f j ≤ a * f i) →
      ∀ D : ℝ, 0 ≤ D → (∀ i ∈ S, f i ≤ D) → ∑ i ∈ S, f i ≤ D / (1 - a))
    R ?_ hstep C hC hcap
  intro S ih hSep D hD hCap
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    have htail : ∑ i ∈ S.erase m, f i ≤ (a * D) / (1 - a) := by
      refine ih (S.erase m) (Finset.erase_ssubset hm) ?_ (a * D) (mul_nonneg ha hD) ?_
      · intro i hi j hj hij
        exact hSep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      · intro i hi
        have hiS := Finset.mem_of_mem_erase hi
        have hmi : m < i :=
          lt_of_le_of_ne (Finset.min'_le S i hiS) (Finset.ne_of_mem_erase hi).symm
        exact (hSep m hm i hiS hmi).trans (mul_le_mul_of_nonneg_left (hCap m hm) ha)
    calc
      _ = (∑ i ∈ S.erase m, f i) + f m := (Finset.sum_erase_add S f hm).symm
      _ ≤ (a * D) / (1 - a) + D := add_le_add htail (hCap m hm)
      _ = _ := by field_simp [hden.ne']; ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne, div_nonneg hD hden.le]

/-- The two assignments' combined rounding contribution, bounded as in (12). -/
theorem rounding_charge {ell : ℕ} (hell : J ≤ ell) (R : Finset ℕ) (q : ℕ → ℕ)
    (hq : ∀ r ∈ R, 44981 ≤ q r)
    (hgrowth : ∀ r ∈ R, ∀ s ∈ R, r < s → 1.02 * (q r : ℝ) ≤ (q s : ℝ))
    (hwitness : ∀ r ∈ R, ∃ k : ℕ, J ≤ k ∧ InSpectrum ell k ∧
      (k : ℝ) ≤ 1.0201 * (q r : ℝ) + 19) :
    ∑ r ∈ R, roundingCost (q r) ≤ 0.0322 * L ell := by
  let C : ℝ := 1.065 * T * (770015 / 48) * L ell
  let a : ℝ := 1 / (1.02 : ℝ)^3
  have hqpos (r : ℕ) (hr : r ∈ R) : 0 < (q r : ℝ) := by
    exact_mod_cast (show 0 < q r from (by decide : 0 < 44981).trans_le (hq r hr))
  have hstep (r : ℕ) (hr : r ∈ R) (s : ℕ) (hs : s ∈ R) (hrs : r < s) :
      b (q s) ≤ a * b (q r) := stage_geometric (hqpos r hr) (hgrowth r hr s hs hrs)
  have hcap (r : ℕ) (hr : r ∈ R) : b (q r) ≤ C := by
    obtain ⟨k, hk, hs, hlink⟩ := hwitness r hr
    exact stage_cap hell hk hs (hqpos r hr) hlink
  have hC : 0 ≤ C := by dsimp [C, T]; have := L_pos ell; positivity
  have hsum := geometric_sum_le (fun r => b (q r))
    (show 0 ≤ a by norm_num [a]) (show a < 1 by norm_num [a]) R hstep C hC hcap
  calc
    _ = (58 * 1.002 * 16) * ∑ r ∈ R, b (q r) := by
      rw [Finset.mul_sum]
      rfl
    _ ≤ (58 * 1.002 * 16) * (C / (1 - a)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (58 * 1.002 * 16 * 1.065 * T * (770015 / 48) / (1 - a)) * L ell := by
      dsimp [C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [T, a]) (L_pos ell).le

theorem total_charge {ell : ℕ} (hell : J ≤ ell) (K R : Finset ℕ) (q : ℕ → ℕ)
    (hK : ∀ k ∈ K, J ≤ k ∧ InSpectrum ell k)
    (hq : ∀ r ∈ R, 44981 ≤ q r)
    (hgrowth : ∀ r ∈ R, ∀ s ∈ R, r < s → 1.02 * (q r : ℝ) ≤ (q s : ℝ))
    (hwitness : ∀ r ∈ R, ∃ k : ℕ, J ≤ k ∧ InSpectrum ell k ∧
      (k : ℝ) ≤ 1.0201 * (q r : ℝ) + 19) :
    (∑ k ∈ K, fractionalCost ell k) + (∑ r ∈ R, roundingCost (q r)) < 0.84 * L ell := by
  linarith [fractional_charge hell K hK, rounding_charge hell R q hq hgrowth hwitness, L_pos ell]

end

end HR.Spectrum


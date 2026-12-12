import HR.Bins
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.GeomSum

/-!
Arithmetic of the vertical columns of the main reservoir (§8.1).
The two budgets apply to every finite prefix of the splitting schedule.
-/

noncomputable section

namespace HR

open Finset

local notation "s₂" => Real.sqrt 2
local notation "r₂" => (Real.sqrt 2 / 2)

def startCol (d : ℕ) : ℕ := ⌈(J₀ : ℝ) * s₂ ^ d⌉₊

def colIdx (j : ℕ) : ℕ := sInf {d : ℕ | j < startCol (d + 1)}

def U0 : ℝ := 0.8 * Real.sqrt (3 * T / J)

def v0 (x0 : ℝ) : ℝ := x0 / (⌈x0 / U0⌉₊ : ℝ)

def vD (x0 : ℝ) (d : ℕ) : ℝ := v0 x0 / (2 : ℝ) ^ d

def vAt (x0 : ℝ) (j : ℕ) : ℝ := vD x0 (colIdx j)

private theorem sqrtTwo_sq : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrtTwo_lower : 1.4142 < s₂ :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem sqrtTwo_upper : s₂ < 1.41422 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem sqrtTwo_gt_one : 1 < s₂ := by linarith [sqrtTwo_lower]

private theorem rate_pos : 0 < r₂ := by linarith [sqrtTwo_lower]

private theorem rate_lt_one : r₂ < 1 := by linarith [sqrtTwo_upper]

private theorem rate_mul_sqrtTwo : r₂ * s₂ = 1 := by nlinarith [sqrtTwo_sq]

private theorem rate_cube_mul_two : r₂ ^ 3 * 2 = r₂ := by
  nlinarith [congrArg (fun z : ℝ => z * s₂) sqrtTwo_sq]

private theorem positive_geom_sum_lt {r : ℝ} (hr : 0 < r) (h1 : r < 1) (N : ℕ) :
    (∑ d ∈ range N, r ^ d) < 1 / (1 - r) := by
  rw [lt_div_iff₀ (sub_pos.mpr h1), geom_sum_mul_neg]
  exact sub_lt_self _ (pow_pos hr N)

@[simp] theorem startCol_zero : startCol 0 = J₀ := by simp [startCol]

theorem startCol_strictMono : StrictMono startCol := by
  apply strictMono_nat_of_lt_succ
  intro d
  have hJ : 0 ≤ (J₀ : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s₂ ^ d := pow_nonneg (Real.sqrt_nonneg _) _
  have hdiff : 1 < (J₀ : ℝ) * s₂ ^ d * (s₂ - 1) := calc
    1 < (J₀ : ℝ) * 1 * (s₂ - 1) := by norm_num [J₀]; linarith [sqrtTwo_lower]
    _ ≤ (J₀ : ℝ) * s₂ ^ d * (s₂ - 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ sqrtTwo_gt_one.le) hJ)
        (sub_nonneg.mpr sqrtTwo_gt_one.le)
  have hstep : (J₀ : ℝ) * s₂ ^ d + 1 ≤ (J₀ : ℝ) * s₂ ^ (d + 1) := by
    rw [pow_succ]
    nlinarith only [hdiff]
  exact_mod_cast
    (Nat.ceil_lt_add_one (mul_nonneg hJ hs)).trans_le
      (hstep.trans (Nat.le_ceil ((J₀ : ℝ) * s₂ ^ (d + 1))))

private theorem le_startCol (d : ℕ) : d ≤ startCol d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => exact Nat.lt_of_le_of_lt ih (startCol_strictMono d.lt_succ_self)

theorem J₀_le_startCol (d : ℕ) : J₀ ≤ startCol d := by
  rw [← startCol_zero]
  exact startCol_strictMono.monotone (Nat.zero_le d)

theorem colIdx_lt_next (j : ℕ) : j < startCol (colIdx j + 1) :=
  Nat.sInf_mem (s := {d : ℕ | j < startCol (d + 1)})
    ⟨j, j.lt_succ_self.trans_le (le_startCol (j + 1))⟩

theorem colIdx_bounds {j : ℕ} (hj : J₀ ≤ j) :
    startCol (colIdx j) ≤ j ∧ j < startCol (colIdx j + 1) := by
  refine ⟨?_, colIdx_lt_next j⟩
  cases h : colIdx j with
  | zero => simpa using hj
  | succ d =>
    by_contra! hlt
    have hmin := Nat.sInf_le (s := {k : ℕ | j < startCol (k + 1)}) (m := d) hlt
    change colIdx j ≤ d at hmin
    omega

theorem colIdx_eq_iff {j d : ℕ} (hj : J₀ ≤ j) :
    colIdx j = d ↔ startCol d ≤ j ∧ j < startCol (d + 1) := by
  constructor
  · rintro rfl
    exact colIdx_bounds hj
  · rintro ⟨hl, hu⟩
    refine le_antisymm (Nat.sInf_le (s := {k : ℕ | j < startCol (k + 1)}) hu) ?_
    by_contra! hlt
    exact (colIdx_lt_next j).not_ge
      ((startCol_strictMono.monotone (Nat.succ_le_of_lt hlt)).trans hl)

theorem colIdx_succ {j : ℕ} (hj : J₀ ≤ j) :
    colIdx (j + 1) =
      if j + 1 < startCol (colIdx j + 1) then colIdx j else colIdx j + 1 := by
  have h := colIdx_bounds hj
  have hj' : J₀ ≤ j + 1 := by omega
  split_ifs with hnext
  · exact (colIdx_eq_iff hj').2 ⟨by omega, hnext⟩
  · have heq : j + 1 = startCol (colIdx j + 1) := by omega
    exact (colIdx_eq_iff hj').2
      ⟨heq.ge, heq ▸ startCol_strictMono (Nat.lt_succ_self (colIdx j + 1))⟩

theorem U0_pos : 0 < U0 := by
  have hJ : 0 < (J : ℝ) := by exact_mod_cast J_pos
  have hT := T_pos
  unfold U0
  positivity

private theorem U0_lower : 0.00000007047 < U0 := calc
  0.00000007047 = (0.8 : ℝ) * (0.00000007047 / 0.8) := by norm_num
  _ < U0 := by
    unfold U0
    exact mul_lt_mul_of_pos_left
      ((Real.lt_sqrt (by norm_num)).2 (by norm_num [T, J])) (by norm_num)

private theorem U0_upper : U0 < 0.00000007048 := calc
  U0 < (0.8 : ℝ) * (0.00000007048 / 0.8) := by
    unfold U0
    exact mul_lt_mul_of_pos_left
      ((Real.sqrt_lt (div_nonneg (mul_nonneg (by norm_num) T_pos.le)
        (Nat.cast_nonneg _)) (by norm_num)).2 (by norm_num [T, J])) (by norm_num)
  _ = 0.00000007048 := by norm_num

private theorem fifty_U0_le : 50 * U0 ≤ 0.4 * Real.sqrt T := by
  have hsmall : Real.sqrt (3 / (J : ℝ)) ≤ 0.01 :=
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by norm_num [J]) |>.le
  have harg : 3 * T / (J : ℝ) = (3 / (J : ℝ)) * T := by ring
  unfold U0
  rw [harg, Real.sqrt_mul (by positivity)]
  calc
    50 * (0.8 * (Real.sqrt (3 / (J : ℝ)) * Real.sqrt T)) =
        (50 * 0.8 * Real.sqrt (3 / (J : ℝ))) * Real.sqrt T := by ring
    _ ≤ 0.4 * Real.sqrt T := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (Real.sqrt_nonneg _)

theorem v0_bounds {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) :
    0.98 * U0 ≤ v0 x0 ∧ v0 x0 ≤ U0 := by
  have hquot : 50 ≤ x0 / U0 := (le_div_iff₀ U0_pos).2 (fifty_U0_le.trans hx0)
  have hceil := Nat.le_ceil (x0 / U0)
  have hround := Nat.ceil_lt_add_one (by linarith : 0 ≤ x0 / U0)
  have hcast : 0 < (⌈x0 / U0⌉₊ : ℝ) := by linarith
  have hscaled : 0.98 * (⌈x0 / U0⌉₊ : ℝ) ≤ x0 / U0 := by linarith
  unfold v0
  refine ⟨(le_div_iff₀ hcast).2 ?_, (div_le_iff₀ hcast).2 ?_⟩
  · have h := mul_le_mul_of_nonneg_right hscaled U0_pos.le
    rw [div_mul_cancel₀ _ U0_pos.ne'] at h
    convert h using 1
    ring
  · have h := mul_le_mul_of_nonneg_left hceil U0_pos.le
    rwa [mul_div_cancel₀ _ U0_pos.ne'] at h

theorem v0_pos {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) : 0 < v0 x0 :=
  (mul_pos (by norm_num) U0_pos).trans_le (v0_bounds hx0).1

theorem vD_pos {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) (d : ℕ) : 0 < vD x0 d :=
  div_pos (v0_pos hx0) (by positivity)

theorem vAt_pos {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) (j : ℕ) : 0 < vAt x0 j :=
  vD_pos hx0 (colIdx j)

@[simp] theorem vD_zero (x0 : ℝ) : vD x0 0 = v0 x0 := by simp [vD]

theorem vD_succ (x0 : ℝ) (d : ℕ) : vD x0 (d + 1) = vD x0 d / 2 := by
  rw [vD, vD, pow_succ, div_div]

theorem vAt_succ (x0 : ℝ) {j : ℕ} (hj : J₀ ≤ j) :
    vAt x0 (j + 1) =
      if j + 1 < startCol (colIdx j + 1) then vAt x0 j else vAt x0 j / 2 := by
  unfold vAt
  rw [colIdx_succ hj]
  split_ifs
  · rfl
  · exact vD_succ x0 (colIdx j)

private theorem b_startCol_le (d : ℕ) :
    b (startCol d) ≤ b J₀ * (r₂ ^ 3) ^ d := by
  have hJ : 0 < (J₀ : ℝ) := by exact_mod_cast J₀_pos
  have hs : 0 < s₂ := by linarith only [sqrtTwo_gt_one]
  have harg : 0 < (J₀ : ℝ) * s₂ ^ d := mul_pos hJ (pow_pos hs _)
  have hpow := pow_le_pow_left₀ harg.le (Nat.le_ceil ((J₀ : ℝ) * s₂ ^ d)) 3
  have hcancel : (r₂ ^ 3) ^ d * (s₂ ^ d) ^ 3 = 1 := by
    rw [← pow_mul r₂, Nat.mul_comm 3 d, pow_mul, ← mul_pow, ← mul_pow,
      rate_mul_sqrtTwo, one_pow, one_pow]
  calc
    b (startCol d) ≤ B / ((J₀ : ℝ) * s₂ ^ d) ^ 3 :=
      div_le_div_of_nonneg_left B_pos.le (pow_pos harg _) hpow
    _ = b J₀ * (r₂ ^ 3) ^ d := by
      apply (div_eq_iff (pow_pos harg 3).ne').2
      symm
      rw [mul_pow, b]
      calc
        B / (J₀ : ℝ) ^ 3 * (r₂ ^ 3) ^ d * ((J₀ : ℝ) ^ 3 * (s₂ ^ d) ^ 3) =
            (B / (J₀ : ℝ) ^ 3 * (J₀ : ℝ) ^ 3) * ((r₂ ^ 3) ^ d * (s₂ ^ d) ^ 3) := by ring
        _ = B := by rw [hcancel, mul_one, div_mul_cancel₀ _ (pow_pos hJ 3).ne']

theorem b_lt_vAt {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0)
    {j : ℕ} (hj : J₀ ≤ j) : b j < vAt x0 j := by
  let d := colIdx j
  have hb := b_anti (J₀_pos.trans_le (J₀_le_startCol d)) (colIdx_bounds hj).1
  have hscale : (r₂ ^ 3) ^ d * (2 : ℝ) ^ d ≤ 1 := by
    rw [← mul_pow, rate_cube_mul_two]
    exact pow_le_one₀ rate_pos.le rate_lt_one.le
  change b j < v0 x0 / (2 : ℝ) ^ d
  apply (lt_div_iff₀ (by positivity)).2
  calc
    b j * (2 : ℝ) ^ d ≤ (b J₀ * (r₂ ^ 3) ^ d) * (2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (hb.trans (b_startCol_le d)) (by positivity)
    _ ≤ b J₀ := by
      rw [mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (b_pos J₀_pos).le
    _ < 0.98 * 0.00000007047 := by norm_num [b, B, J, J₀]
    _ ≤ 0.98 * U0 := mul_le_mul_of_nonneg_left U0_lower.le (by norm_num)
    _ ≤ v0 x0 := (v0_bounds hx0).1

private theorem b_J₀_lt_one : b J₀ < 1 := by norm_num [b, B, J, J₀]

private theorem startCol_tail_le (d : ℕ) :
    b (startCol d) / (1 - b (startCol d)) ≤ 1.003 * T * (r₂ ^ 3) ^ d := by
  have hmono := b_anti J₀_pos (J₀_le_startCol d)
  have hpos : 0 < b (startCol d) := b_pos (J₀_pos.trans_le (J₀_le_startCol d))
  have hbase : b J₀ / (1 - b J₀) ≤ 1.003 * T := by norm_num [b, B, J, J₀, T]
  calc
    b (startCol d) / (1 - b (startCol d)) ≤ b (startCol d) / (1 - b J₀) :=
      div_le_div_of_nonneg_left hpos.le (sub_pos.mpr b_J₀_lt_one) (sub_le_sub_left hmono _)
    _ ≤ (b J₀ * (r₂ ^ 3) ^ d) / (1 - b J₀) :=
      div_le_div_of_nonneg_right (b_startCol_le d) (sub_pos.mpr b_J₀_lt_one).le
    _ = (b J₀ / (1 - b J₀)) * (r₂ ^ 3) ^ d := by ring
    _ ≤ 1.003 * T * (r₂ ^ 3) ^ d :=
      mul_le_mul_of_nonneg_right hbase (pow_nonneg (pow_nonneg rate_pos.le _) _)

private theorem split_height_le {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) (d : ℕ) :
    (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD x0 d ≤
      (1.003 * T * r₂ ^ 3 / v0 x0) * r₂ ^ d := by
  have hpower : (r₂ ^ 3) ^ (d + 1) * (2 : ℝ) ^ d = r₂ ^ d * r₂ ^ 3 := by
    rw [pow_succ, mul_right_comm, ← mul_pow, rate_cube_mul_two]
  calc
    (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD x0 d ≤
        (1.003 * T * (r₂ ^ 3) ^ (d + 1)) / vD x0 d :=
      div_le_div_of_nonneg_right (startCol_tail_le (d + 1)) (vD_pos hx0 d).le
    _ = (1.003 * T * r₂ ^ 3 / v0 x0) * r₂ ^ d := by
      rw [vD, div_div_eq_mul_div, mul_assoc, hpower]
      ring

private theorem rate_height_factor : r₂ ^ 3 * (1 / (1 - r₂)) = 1 / (2 * (s₂ - 1)) := by
  have hc : r₂ ^ 3 = s₂ / 4 := by linarith only [rate_cube_mul_two]
  rw [← mul_div_assoc, mul_one, hc]
  have h₁ : 0 < 1 - r₂ := sub_pos.mpr rate_lt_one
  have h₂ : 0 < 2 * (s₂ - 1) := mul_pos (by norm_num) (sub_pos.mpr sqrtTwo_gt_one)
  apply (div_eq_div_iff h₁.ne' h₂.ne').2
  nlinarith only [sqrtTwo_sq]

private theorem height_numerical :
    (0.55 + 1.003 / (2 * (s₂ - 1))) * T / (0.98 * U0) < 0.00297 := by
  have hcoeff : 0.55 + 1.003 / (2 * (s₂ - 1)) ≤
      (0.55 + 1.003 / (2 * (1.4142 - 1)) : ℝ) := by
    refine add_le_add le_rfl ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right sqrtTwo_lower.le _) (by norm_num))
  have hcoeff' : 0 ≤ (0.55 + 1.003 / (2 * (1.4142 - 1)) : ℝ) := by norm_num
  calc
    (0.55 + 1.003 / (2 * (s₂ - 1))) * T / (0.98 * U0) ≤
        (0.55 + 1.003 / (2 * (1.4142 - 1))) * T / (0.98 * U0) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff T_pos.le)
        (mul_nonneg (by norm_num) U0_pos.le)
    _ ≤ (0.55 + 1.003 / (2 * (1.4142 - 1))) * T / (0.98 * 0.00000007047) :=
      div_le_div_of_nonneg_left (mul_nonneg hcoeff' T_pos.le) (by norm_num)
        (mul_le_mul_of_nonneg_left U0_lower.le (by norm_num))
    _ < 0.00297 := by norm_num [T]

/-- Total height of the strips, up to any finite number of splits. -/
theorem reservoir_height_budget {x0 y0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0)
    (harea : x0 * y0 ≤ 0.55 * T) (N : ℕ) :
    x0 * y0 / v0 x0 +
        (∑ d ∈ range N, (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD x0 d)
      < 0.00297 := by
  have hv := v0_pos hx0
  have hc : 0 ≤ 1.003 * T * r₂ ^ 3 / v0 x0 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) T_pos.le) (pow_nonneg rate_pos.le _)) hv.le
  have hsum :
      (∑ d ∈ range N, (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD x0 d) ≤
        (1.003 * T * r₂ ^ 3 / v0 x0) * (1 / (1 - r₂)) := calc
    _ ≤ ∑ d ∈ range N, (1.003 * T * r₂ ^ 3 / v0 x0) * r₂ ^ d :=
      sum_le_sum fun d _ => split_height_le hx0 d
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (positive_geom_sum_lt rate_pos rate_lt_one N).le hc
  calc
    _ ≤ 0.55 * T / v0 x0 + (1.003 * T * r₂ ^ 3 / v0 x0) * (1 / (1 - r₂)) :=
      add_le_add (div_le_div_of_nonneg_right harea hv.le) hsum
    _ = (0.55 * T + 1.003 * T * (r₂ ^ 3 * (1 / (1 - r₂)))) / v0 x0 := by ring
    _ = (0.55 + 1.003 / (2 * (s₂ - 1))) * T / v0 x0 := by rw [rate_height_factor]; ring
    _ ≤ (0.55 + 1.003 / (2 * (s₂ - 1))) * T / (0.98 * U0) := by
      refine div_le_div_of_nonneg_left ?_ (mul_pos (by norm_num) U0_pos) (v0_bounds hx0).1
      exact mul_nonneg
        (add_nonneg (by norm_num) (div_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr sqrtTwo_gt_one.le)))) T_pos.le
    _ < 0.00297 := height_numerical

private theorem startCol_gap_lt (d : ℕ) :
    ((startCol (d + 1) - startCol d : ℕ) : ℝ) <
      (J₀ : ℝ) * (s₂ - 1) * s₂ ^ d + 1 := by
  have hl : (J₀ : ℝ) * s₂ ^ d ≤ (startCol d : ℝ) := Nat.le_ceil _
  have hu : (startCol (d + 1) : ℝ) < (J₀ : ℝ) * s₂ ^ (d + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [Nat.cast_sub (startCol_strictMono d.lt_succ_self).le]
  rw [pow_succ] at hu
  nlinarith only [hl, hu]

private theorem block_width_le {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) (d : ℕ) :
    ((startCol (d + 1) - startCol d : ℕ) : ℝ) * vD x0 d ≤
      U0 * ((J₀ : ℝ) * (s₂ - 1) * r₂ ^ d + (1 / 2 : ℝ) ^ d) := calc
  _ ≤ ((startCol (d + 1) - startCol d : ℕ) : ℝ) * (U0 / (2 : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (v0_bounds hx0).2 (by positivity)) (Nat.cast_nonneg _)
  _ ≤ ((J₀ : ℝ) * (s₂ - 1) * s₂ ^ d + 1) * (U0 / (2 : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_right (startCol_gap_lt d).le (div_nonneg U0_pos.le (by positivity))
  _ = _ := by rw [div_pow, div_pow]; ring

private theorem sum_vAt_block (x0 : ℝ) (d : ℕ) :
    (∑ j ∈ Ico (startCol d) (startCol (d + 1)), vAt x0 j) =
      ((startCol (d + 1) - startCol d : ℕ) : ℝ) * vD x0 d := calc
  _ = ∑ _j ∈ Ico (startCol d) (startCol (d + 1)), vD x0 d := by
    apply sum_congr rfl
    intro j hj
    have h := mem_Ico.mp hj
    unfold vAt
    rw [(colIdx_eq_iff ((J₀_le_startCol d).trans h.1)).2 h]
  _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]

private theorem sum_vAt_blocks (x0 : ℝ) (N : ℕ) :
    (∑ j ∈ Ico J₀ (startCol N), vAt x0 j) =
      ∑ d ∈ range N, ((startCol (d + 1) - startCol d : ℕ) : ℝ) * vD x0 d := by
  induction N with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ← ih, ← sum_vAt_block,
      sum_Ico_consecutive _ (J₀_le_startCol d) (startCol_strictMono d.lt_succ_self).le]

private theorem width_numerical : U0 * ((J₀ : ℝ) * s₂ + 2) < 0.00449 := calc
  U0 * ((J₀ : ℝ) * s₂ + 2) ≤ 0.00000007048 * ((J₀ : ℝ) * 1.41422 + 2) := by
    have hJ : 0 ≤ (J₀ : ℝ) := Nat.cast_nonneg _
    have hs : 0 ≤ s₂ := Real.sqrt_nonneg _
    exact mul_le_mul U0_upper.le
      (add_le_add (mul_le_mul_of_nonneg_left sqrtTwo_upper.le hJ) le_rfl)
      (by positivity) (by norm_num)
  _ < 0.00449 := by norm_num [J₀]

/-- Sum of the widths charged for the last strip of each nominal bin in a finite prefix. -/
theorem reservoir_width_budget {x0 : ℝ} (hx0 : 0.4 * Real.sqrt T ≤ x0) (N : ℕ) :
    (∑ j ∈ Ico J₀ N, vAt x0 j) < 0.00449 := by
  let c := (J₀ : ℝ) * (s₂ - 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr sqrtTwo_gt_one.le)
  have hscale : c * (1 / (1 - r₂)) = (J₀ : ℝ) * s₂ := calc
    _ = c / (1 - r₂) := by ring
    _ = _ := by
      apply (div_eq_iff (sub_pos.mpr rate_lt_one).ne').2
      have h : s₂ - 1 = s₂ * (1 - r₂) := by nlinarith only [sqrtTwo_sq]
      change (J₀ : ℝ) * (s₂ - 1) = _
      rw [h, mul_assoc]
  have hhalf : (∑ d ∈ range N, (1 / 2 : ℝ) ^ d) ≤ 2 := calc
    _ ≤ 1 / (1 - (1 / 2 : ℝ)) := (positive_geom_sum_lt (by norm_num) (by norm_num) N).le
    _ = 2 := by norm_num
  calc
    _ ≤ ∑ j ∈ Ico J₀ (startCol N), vAt x0 j :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (le_startCol N))
        (fun j _ _ => (vAt_pos hx0 j).le)
    _ = ∑ d ∈ range N, ((startCol (d + 1) - startCol d : ℕ) : ℝ) * vD x0 d :=
      sum_vAt_blocks x0 N
    _ ≤ ∑ d ∈ range N, U0 * (c * r₂ ^ d + (1 / 2 : ℝ) ^ d) :=
      sum_le_sum fun d _ => block_width_le hx0 d
    _ = U0 * (c * (∑ d ∈ range N, r₂ ^ d) + (∑ d ∈ range N, (1 / 2 : ℝ) ^ d)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
    _ ≤ U0 * (c * (1 / (1 - r₂)) + 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (positive_geom_sum_lt rate_pos rate_lt_one N).le hc)
          hhalf) U0_pos.le
    _ = U0 * ((J₀ : ℝ) * s₂ + 2) := by rw [hscale]
    _ < 0.00449 := width_numerical

private theorem sqrt_T_upper : Real.sqrt T < 0.0000108 :=
  (Real.sqrt_lt T_pos.le (by norm_num)).2 (by norm_num [T])

theorem reservoir_long_side_budget :
    (0.00297 : ℝ) + 0.00449 + 2 * Real.sqrt T < 0.0075 := by
  linarith only [sqrt_T_upper]

theorem reservoir_short_side_budget :
    (0.00297 : ℝ) + 2 * Real.sqrt T < 0.003 := by
  linarith only [sqrt_T_upper]

end HR

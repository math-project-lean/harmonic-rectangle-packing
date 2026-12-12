import HR.Seed
import HR.FreeAreaPhase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite rounding-error budgets for the simultaneous splits in §7.2. -/

noncomputable section

namespace HR

open Finset

private theorem one_lt_q (i : ℕ) : 1 < q i :=
  (by decide : 1 < J₀).trans_le (q_ge_J₀ i)

private theorem min_bin_width_mul_le (i l : ℕ) (hl : 0 < l) :
    min (qTop i) (b l / 0.12) * (l : ℝ) ≤ B / (0.493 * (q i : ℝ)^2) := by
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  have hq : 0 < q i := J₀_pos.trans_le (q_ge_J₀ i)
  have hqr : 0 < (q i : ℝ) := by exact_mod_cast hq
  by_cases h : (0.493 : ℝ) * (l : ℝ) ≤ (q i : ℝ)
  · have hs : (l : ℝ) ≤ (q i : ℝ) / 0.493 :=
      (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm (l : ℝ)] using h)
    calc
      _ ≤ b (q i) * (l : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hlr.le
      _ ≤ b (q i) * ((q i : ℝ) / 0.493) := mul_le_mul_of_nonneg_left hs (b_pos hq).le
      _ = _ := by unfold b; field_simp [hqr.ne']
  · calc
      _ ≤ (b l / 0.12) * (l : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hlr.le
      _ = B / (0.12 * (l : ℝ)^2) := by unfold b; field_simp [hlr.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left B_pos.le (by positivity)
        calc
          0.493 * (q i : ℝ)^2 ≤ 0.493 * (0.493 * (l : ℝ))^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqr.le (le_of_not_ge h) 2)
              (by norm_num)
          _ = (0.493 : ℝ)^3 * (l : ℝ)^2 := by ring
          _ ≤ 0.12 * (l : ℝ)^2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The width error charged to any one window during phase `i`. -/
theorem widthErr_bound (i l : ℕ) (hl : J ≤ l) :
    (8 * 16 * 20 * min (qTop i) (b l / 0.12)) / L l ≤ widthErr i := by
  have hlr : (J : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hJ : 0 < (J : ℝ) := by exact_mod_cast J_pos
  have hlpos : 0 < l := J_pos.trans_le hl
  have hscale : (l : ℝ) + 15 ≤ (1 + 15 / (J : ℝ)) * (l : ℝ) := by
    have hone : (1 : ℝ) ≤ (l : ℝ) / (J : ℝ) :=
      (le_div_iff₀ hJ).2 (by simpa only [one_mul] using hlr)
    calc
      _ ≤ (l : ℝ) + 15 * ((l : ℝ) / (J : ℝ)) := by linarith only [hone]
      _ = _ := by ring
  have hm : 0 ≤ min (qTop i) (b l / 0.12) :=
    le_min (b_pos (J₀_pos.trans_le (q_ge_J₀ i))).le (by have := b_pos hlpos; positivity)
  unfold L widthErr
  calc
    _ = (8 * 16 * 20 / 48 : ℝ) * (min (qTop i) (b l / 0.12) * ((l : ℝ) + 15)) := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ (8 * 16 * 20 / 48 : ℝ) * (1 + 15 / (J : ℝ)) *
          (min (qTop i) (b l / 0.12) * (l : ℝ)) := by
      rw [mul_assoc (8 * 16 * 20 / 48 : ℝ) (1 + 15 / (J : ℝ)),
        mul_left_comm (1 + 15 / (J : ℝ)) (min (qTop i) (b l / 0.12))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hm) (by norm_num)
    _ ≤ (8 * 16 * 20 / 48 : ℝ) * (1 + 15 / (J : ℝ)) *
          (B / (0.493 * (q i : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (min_bin_width_mul_le i l hlpos) (by positivity)
    _ = _ := by rw [← div_div]; ring

private def heightTail (j : ℕ) : ℝ := B / (2 * ((j : ℝ) - 1)^2)

private theorem heightTail_nonneg (j : ℕ) : 0 ≤ heightTail j := by
  unfold heightTail
  have := B_pos
  positivity

private theorem b_le_heightTail_sub (j : ℕ) (hj : 1 < j) :
    b j ≤ heightTail j - heightTail (j + 1) := by
  have hjr : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith only [hjr]
  have hj1 : 0 < (j : ℝ) - 1 := sub_pos.mpr hjr
  simp only [heightTail, b, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp [hj0.ne', hj1.ne']
  nlinarith only [mul_nonneg B_pos.le (show 0 ≤ 3 * (j : ℝ) - 2 by linarith only [hjr])]

/-- Charge all contributing height bins in a phase, including an arbitrary finite subset. -/
theorem heightErr_bound (i : ℕ) (F : Finset ℕ) (h : ∀ j ∈ F, q i ≤ j) :
    (∑ j ∈ F, 8 * (2.55 + 1.90) * b j) ≤ heightErr i := by
  let N := max (q i) (F.sup id)
  have hN : q i ≤ N := le_max_left _ _
  have hsub : F ⊆ Icc (q i) N := by
    intro j hj
    exact mem_Icc.mpr ⟨h j hj, (Finset.le_sup (f := id) hj).trans (le_max_right _ _)⟩
  have hsum : ∑ j ∈ F, b j ≤ heightTail (q i) := calc
    _ ≤ ∑ j ∈ Icc (q i) N, b j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
        (b_pos ((J₀_pos.trans_le (q_ge_J₀ i)).trans_le (mem_Icc.mp hj).1)).le)
    _ ≤ ∑ j ∈ Icc (q i) N, (heightTail j - heightTail (j + 1)) :=
      sum_le_sum (fun j hj => b_le_heightTail_sub j ((one_lt_q i).trans_le (mem_Icc.mp hj).1))
    _ = heightTail (q i) - heightTail (N + 1) := by
      simpa only [neg_sub_neg] using (sum_Icc_sub hN (fun j => -heightTail j))
    _ ≤ heightTail (q i) := sub_le_self _ (heightTail_nonneg _)
  rw [← mul_sum]
  calc
    _ ≤ (8 * (2.55 + 1.90)) * heightTail (q i) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by unfold heightTail heightErr; ring

private theorem phase_predecessor_growth (i : ℕ) :
    (1.02 : ℝ)^i * ((J₀ : ℝ) - 1) ≤ (q i : ℝ) - 1 := by
  induction i with
  | zero =>
    change (1.02 : ℝ)^0 * ((J₀ : ℝ) - 1) ≤ (J₀ : ℝ) - 1
    rw [pow_zero, one_mul]
  | succ i ih =>
    calc
      _ = (1.02 : ℝ) * ((1.02 : ℝ)^i * ((J₀ : ℝ) - 1)) := by rw [pow_succ]; ring
      _ ≤ (1.02 : ℝ) * ((q i : ℝ) - 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (q (i + 1) : ℝ) - 1 := by linarith only [(q_step i).2.2.1]

private theorem sum_phase_inverse_sq_le (n : ℕ) :
    (∑ i ∈ range n, 1 / ((q i : ℝ) - 1)^2) ≤
      (1 / ((J₀ : ℝ) - 1)^2) * (1 / (1 - 1 / (1.02 : ℝ)^2)) := by
  let r : ℝ := 1 / (1.02 : ℝ)^2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : 0 < 1 - r := by norm_num [r]
  have hgeo : (∑ i ∈ range n, r^i) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hr1, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hr _)
  have hJ : 0 < (J₀ : ℝ) - 1 := by norm_num [J₀]
  calc
    _ ≤ ∑ i ∈ range n, (1 / ((J₀ : ℝ) - 1)^2) * r^i := by
      apply sum_le_sum
      intro i _
      have hp : 0 < (1.02 : ℝ)^i * ((J₀ : ℝ) - 1) := by positivity
      calc
        _ ≤ 1 / ((1.02 : ℝ)^i * ((J₀ : ℝ) - 1))^2 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hp 2)
            (pow_le_pow_left₀ hp.le (phase_predecessor_growth i) 2)
        _ = _ := by
          have hr_pow : r^i = 1 / ((1.02 : ℝ)^i)^2 := by
            dsimp [r]
            rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm 2 i, pow_mul]
          rw [hr_pow, mul_one_div, div_div, mul_pow, mul_comm (((1.02 : ℝ)^i)^2)]
    _ = (1 / ((J₀ : ℝ) - 1)^2) * ∑ i ∈ range n, r^i := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (by positivity)

/-- The sum of both rounding errors over any finite prefix of phases. -/
theorem sum_splitErr (n : ℕ) : (∑ i ∈ range n, splitErr i) ≤ 0.0172 := by
  let Cw : ℝ := 8 * 16 * 20 / 48 * (1 + 15 / (J : ℝ)) / 0.493 * B
  let Ch : ℝ := 8 * (2.55 + 1.90) * B / 2
  let G : ℝ := (1 / ((J₀ : ℝ) - 1)^2) * (1 / (1 - 1 / (1.02 : ℝ)^2))
  have hCw : 0 ≤ Cw := by norm_num [Cw, B, J]
  have hCh : 0 ≤ Ch := by norm_num [Ch, B, J]
  have hW : (∑ i ∈ range n, widthErr i) < 0.0147 := by
    calc
      _ ≤ ∑ i ∈ range n, Cw * (1 / ((q i : ℝ) - 1)^2) := by
        apply sum_le_sum
        intro i _
        have hq : (1 : ℝ) < (q i : ℝ) := by exact_mod_cast one_lt_q i
        rw [mul_one_div]
        change Cw / (q i : ℝ)^2 ≤ _
        exact div_le_div_of_nonneg_left hCw
          (pow_pos (sub_pos.mpr hq) 2)
          (pow_le_pow_left₀ (sub_nonneg.mpr hq.le) (sub_le_self _ zero_le_one) 2)
      _ = Cw * ∑ i ∈ range n, 1 / ((q i : ℝ) - 1)^2 := by rw [mul_sum]
      _ ≤ Cw * G := mul_le_mul_of_nonneg_left (sum_phase_inverse_sq_le n) hCw
      _ < 0.0147 := by norm_num [Cw, G, B, J, J₀]
  have hH : (∑ i ∈ range n, heightErr i) < 0.0025 := by
    calc
      _ = ∑ i ∈ range n, Ch * (1 / ((q i : ℝ) - 1)^2) := by
        apply sum_congr rfl
        intro i _
        rw [mul_one_div]
        unfold heightErr
        dsimp [Ch]
        rw [div_div]
      _ = Ch * ∑ i ∈ range n, 1 / ((q i : ℝ) - 1)^2 := by rw [mul_sum]
      _ ≤ Ch * G := mul_le_mul_of_nonneg_left (sum_phase_inverse_sq_le n) hCh
      _ < 0.0025 := by norm_num [Ch, G, B, J, J₀]
  simp only [splitErr, sum_add_distrib]
  linarith only [hW, hH]

theorem splitErr_nonneg (i : ℕ) : 0 ≤ splitErr i := by
  unfold splitErr widthErr heightErr
  have := B_pos
  positivity

end HR

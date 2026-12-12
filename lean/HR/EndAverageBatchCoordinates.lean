import HR.EndAverageBatchGeometry
import Mathlib.Data.Fintype.Sum

open Finset
open scoped BigOperators

noncomputable section
namespace HR

def endBatchBins (i N : ℕ) : Finset ℕ := Ico (max J (q i)) N

abbrev EndBatchBin (i N : ℕ) := ↥(endBatchBins i N)
abbrev EndBatchCoord (i N : ℕ) := EndBatchBin i N ⊕ EndBatchBin i N

def endBatchWidthScale (i j : ℕ) : ℝ := 20 * min (qTop i) (b j / 0.12)

def endBatchHeightScale (j : ℕ) : ℝ := (2.55 + 1.90) * b j

private theorem endBatch_bin_pos {i N : ℕ} (j : EndBatchBin i N) : 0 < j.val :=
  J_pos.trans_le ((le_max_left J (q i)).trans (mem_Ico.mp j.property).1)

private theorem endBatch_widthScale_pos (i : ℕ) {j : ℕ} (hj : 0 < j) :
    0 < endBatchWidthScale i j := by
  have hi : 0 < qTop i := b_pos (J₀_pos.trans_le (q_ge_J₀ i))
  have hb : 0 < b j := b_pos hj
  exact mul_pos (by norm_num) (lt_min hi (div_pos hb (by norm_num)))

private theorem endBatch_heightScale_pos {j : ℕ} (hj : 0 < j) :
    0 < endBatchHeightScale j :=
  mul_pos (by norm_num) (b_pos hj)

def endBatchVec {i N : ℕ} (r : Box) : EndBatchCoord i N → ℝ
  | .inl j => if j.val = bin r.h then r.w / endBatchWidthScale i j.val else 0
  | .inr j => if j.val = bin r.h then endD r.h r.w / endBatchHeightScale j.val else 0

def endBatchCoeff {i N : ℕ} (l : ℕ) : EndBatchCoord i N → ℝ
  | .inl j => if j.val ∈ window l then endBatchWidthScale i j.val / L l else 0
  | .inr j => if j.val < l + 16 then endBatchHeightScale j.val else 0

theorem endBatch_coeff_nonneg {i N : ℕ} (l : ℕ) (c : EndBatchCoord i N) :
    0 ≤ endBatchCoeff l c := by
  cases c with
  | inl j =>
    exact ite_nonneg (div_nonneg (endBatch_widthScale_pos i (endBatch_bin_pos j)).le (L_pos l).le)
      le_rfl
  | inr j => exact ite_nonneg (endBatch_heightScale_pos (endBatch_bin_pos j)).le le_rfl

private theorem endBatch_vec_nonneg {i N : ℕ} {r : Box} (hr : Row r) (c : EndBatchCoord i N) :
    0 ≤ endBatchVec r c := by
  have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
  have hD : 0 ≤ endD r.h r.w := by
    have h := remCost_nonneg hw hr.1.le
    unfold endD
    exact add_nonneg (mul_nonneg (by norm_num) hr.1.le) (mul_nonneg (by norm_num) h)
  cases c with
  | inl j =>
    exact ite_nonneg (div_nonneg hw (endBatch_widthScale_pos i (endBatch_bin_pos j)).le) le_rfl
  | inr j =>
    exact ite_nonneg (div_nonneg hD (endBatch_heightScale_pos (endBatch_bin_pos j)).le) le_rfl

private theorem endBatch_sum_bin {i N j : ℕ} (hj : j ∈ endBatchBins i N)
    (f : EndBatchBin i N → ℝ) :
    (∑ k : EndBatchBin i N, if k.val = j then f k else 0) = f ⟨j, hj⟩ := by
  classical
  let k₀ : EndBatchBin i N := ⟨j, hj⟩
  calc
    _ = ∑ k : EndBatchBin i N, if k = k₀ then f k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      have heq : k = k₀ ↔ k.val = j := Subtype.ext_iff
      simp only [heq]
    _ = _ := by simp [k₀]

theorem endBatch_bin_mem {i N : ℕ} {r : Box} {t : ℝ} (hr : EndBatchStrip i r)
    (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88) (hN : max J (q i) < N)
    (hcut : b N < 0.12 * r.h) :
    bin (endBatchLeft r t).h ∈ endBatchBins i N := by
  obtain ⟨hrow, hcap⟩ := endBatch_left_row hr ht
  have hqtop : 0 < qTop i := b_pos (J₀_pos.trans_le (q_ge_J₀ i))
  have hq : q i ≤ bin (endBatchLeft r t).h :=
    le_bin hrow.1 (hcap.trans (mul_le_of_le_one_left hqtop.le (by norm_num)))
  have hlt : bin (endBatchLeft r t).h < N :=
    bin_lt (J_pos.trans (lt_of_le_of_lt (le_max_left J (q i)) hN))
      (hcut.trans_le (mul_le_mul_of_nonneg_right ht.1 hr.pos.le))
  exact mem_Ico.mpr ⟨max_le hrow.index hq, hlt⟩

theorem endBatch_left_vec_norm {i N : ℕ} {r : Box} {t : ℝ} (hr : EndBatchStrip i r)
    (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88)
    (hj : bin (endBatchLeft r t).h ∈ endBatchBins i N) :
    (∑ c : EndBatchCoord i N, |endBatchVec (endBatchLeft r t) c|) ≤ 2 := by
  let R := endBatchLeft r t
  have hrow : Row R := (endBatch_left_row hr ht).1
  have hbw : r.h ≤ b (bin R.h) / 0.12 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.12)).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right ht.1 hr.pos.le).trans hrow.height.2)
  have hw : R.w ≤ endBatchWidthScale i (bin R.h) :=
    hr.width_le.trans (mul_le_mul_of_nonneg_left (le_min hr.cap hbw) (by norm_num))
  have hh : endD R.h R.w ≤ endBatchHeightScale (bin R.h) := by
    have hle := remCost_le_height (hrow.1.le.trans hrow.2.1) hrow.1
    calc
      _ ≤ 2.55 * R.h + 1.90 * R.h :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by norm_num))
      _ = (2.55 + 1.90) * R.h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow.height.2 (by norm_num)
  have hj0 : 0 < bin R.h := J_pos.trans_le hrow.index
  change (∑ c : EndBatchCoord i N, |endBatchVec R c|) ≤ 2
  simp only [abs_of_nonneg (endBatch_vec_nonneg hrow _)]
  rw [Fintype.sum_sum_type]
  simp only [endBatchVec]
  rw [endBatch_sum_bin hj, endBatch_sum_bin hj]
  have hw' := (div_le_one (endBatch_widthScale_pos i hj0)).2 hw
  have hh' := (div_le_one (endBatch_heightScale_pos hj0)).2 hh
  exact (add_le_add hw' hh').trans_eq (by norm_num)

theorem endBatch_pair_vec_norm {i N : ℕ} {r : Box} {t : ℝ} (hr : EndBatchStrip i r)
    (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88)
    (h₁ : bin (endBatchLeft r t).h ∈ endBatchBins i N)
    (h₂ : bin (endBatchRight r t).h ∈ endBatchBins i N) :
    (∑ c : EndBatchCoord i N,
      |endBatchVec (endBatchLeft r t) c + endBatchVec (endBatchRight r t) c|) ≤ 4 := by
  calc
    _ ≤ ∑ c : EndBatchCoord i N,
        (|endBatchVec (endBatchLeft r t) c| + |endBatchVec (endBatchRight r t) c|) :=
      Finset.sum_le_sum (fun c _ => abs_add_le _ _)
    _ ≤ 4 := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add (endBatch_left_vec_norm hr ht h₁)
        (endBatch_left_vec_norm hr (endBatch_reflect_mem ht) h₂)).trans_eq (by norm_num)

private theorem endBatch_row_dot {i N l : ℕ} {r : Box} (hl : J ≤ l) (hr : Row r)
    (hj : bin r.h ∈ endBatchBins i N) (hstrict : r.h < b (bin r.h)) :
    (∑ c : EndBatchCoord i N, endBatchCoeff l c * endBatchVec r c) =
      endCharge (x l) (z l) (L l) r.w r.h := by
  rw [Fintype.sum_sum_type]
  simp only [endBatchVec, mul_ite, mul_zero]
  rw [endBatch_sum_bin hj, endBatch_sum_bin hj]
  simp only [endBatchCoeff, endBatch_window_iff hl hr,
    endBatch_gate_iff hl hr hstrict]
  have hj0 : 0 < bin r.h := J_pos.trans_le hr.index
  have hwEq : (endBatchWidthScale i (bin r.h) / L l) *
      (r.w / endBatchWidthScale i (bin r.h)) = r.w / L l := by
    field_simp [(endBatch_widthScale_pos i hj0).ne', (L_pos l).ne']
  have hhEq : endBatchHeightScale (bin r.h) *
      (endD r.h r.w / endBatchHeightScale (bin r.h)) = endD r.h r.w :=
    mul_div_cancel₀ _ (endBatch_heightScale_pos hj0).ne'
  simp only [endCharge, ite_mul, zero_mul, hwEq, hhEq]

theorem endBatch_pair_dot {i N l : ℕ} {r : Box} {t : ℝ}
    (hl : J ≤ l) (hr : EndBatchStrip i r) (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88)
    (h₁ : bin (endBatchLeft r t).h ∈ endBatchBins i N)
    (h₂ : bin (endBatchRight r t).h ∈ endBatchBins i N)
    (hs₁ : (endBatchLeft r t).h < b (bin (endBatchLeft r t).h))
    (hs₂ : (endBatchRight r t).h < b (bin (endBatchRight r t).h)) :
    (∑ c : EndBatchCoord i N, endBatchCoeff l c *
      (endBatchVec (endBatchLeft r t) c + endBatchVec (endBatchRight r t) c)) =
      endBatchPairCharge l r t := by
  simp only [mul_add, Finset.sum_add_distrib, endBatchPairCharge]
  rw [endBatch_row_dot hl (endBatch_left_row hr ht).1 h₁ hs₁,
    endBatch_row_dot (r := endBatchRight r t) hl
      (endBatch_left_row hr (endBatch_reflect_mem ht)).1 h₂ hs₂]
  rfl

private theorem endBatch_widthCoeff_sum {i N l : ℕ} (hl : J ≤ l) :
    (∑ j : EndBatchBin i N, 8 * endBatchCoeff l (.inl j)) ≤
      (8 * 16 * 20 * min (qTop i) (b l / 0.12)) / L l := by
  let Q := (endBatchBins i N).filter (· ∈ window l)
  let U := 8 * endBatchWidthScale i l / L l
  have hU : 0 ≤ U := by
    have hp := endBatch_widthScale_pos i (J_pos.trans_le hl)
    exact div_nonneg (mul_nonneg (by norm_num) hp.le) (L_pos l).le
  have hsub : Q ⊆ window l := fun j hj => (Finset.mem_filter.mp hj).2
  have hscale : ∀ j ∈ Q, 8 * (endBatchWidthScale i j / L l) ≤ U := by
    intro j hj
    have hlj := (Finset.mem_Ico.mp (hsub hj)).1
    have hbj := b_anti (J_pos.trans_le hl) hlj
    have hm : min (qTop i) (b j / 0.12) ≤ min (qTop i) (b l / 0.12) :=
      min_le_min le_rfl (div_le_div_of_nonneg_right hbj (by norm_num))
    have hsc : endBatchWidthScale i j ≤ endBatchWidthScale i l :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    calc
      _ ≤ 8 * (endBatchWidthScale i l / L l) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsc (L_pos l).le) (by norm_num)
      _ = _ := by dsimp [U]; ring
  change (∑ j : EndBatchBin i N,
    8 * (if j.val ∈ window l then endBatchWidthScale i j.val / L l else 0)) ≤ _
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_coe_sort (s := endBatchBins i N)
    (fun j : ℕ => if j ∈ window l then 8 * (endBatchWidthScale i j / L l) else 0),
    ← Finset.sum_filter]
  change (∑ j ∈ Q, 8 * (endBatchWidthScale i j / L l)) ≤ _
  calc
    _ ≤ ∑ _j ∈ Q, U := Finset.sum_le_sum hscale
    _ ≤ ∑ _j ∈ window l, U :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hU)
    _ = _ := by
      have hc : (window l).card = 16 := by simp [window]
      rw [Finset.sum_const, hc, nsmul_eq_mul]
      dsimp [U, endBatchWidthScale]
      norm_num
      ring

theorem endBatch_coeff_sum_le {i N l : ℕ} (hl : J ≤ l)
    (hWidth : ∀ l : ℕ, J ≤ l →
      (8 * 16 * 20 * min (qTop i) (b l / 0.12)) / L l ≤ widthErr i)
    (hHeight : ∀ F : Finset ℕ, (∀ j ∈ F, q i ≤ j) →
      (∑ j ∈ F, 8 * (2.55 + 1.90) * b j) ≤ heightErr i) :
    (∑ c : EndBatchCoord i N, 8 * endBatchCoeff l c) ≤ splitErr i := by
  rw [Fintype.sum_sum_type, splitErr]
  apply add_le_add ((endBatch_widthCoeff_sum hl).trans (hWidth l hl))
  let Q := (endBatchBins i N).filter (· < l + 16)
  change (∑ j : EndBatchBin i N,
    8 * (if j.val < l + 16 then endBatchHeightScale j.val else 0)) ≤ _
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_coe_sort (s := endBatchBins i N)
    (fun j : ℕ => if j < l + 16 then 8 * endBatchHeightScale j else 0),
    ← Finset.sum_filter]
  change (∑ j ∈ Q, 8 * endBatchHeightScale j) ≤ _
  simp only [endBatchHeightScale, ← mul_assoc]
  exact hHeight Q (fun j hj =>
    (le_max_right J (q i)).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1)

end HR
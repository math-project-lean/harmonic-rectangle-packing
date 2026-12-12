import HR.Reservoir
import HR.Seed

/-! Column partition, balance, and halving in the main reservoir. -/

noncomputable section

namespace HR

open Finset

def Columns (P : Box) (j : ℕ) (C : Multiset Box) : Prop :=
  ∀ c ∈ C, c.w = vAt P.w j ∧ 0 < c.h

private def colHeight (P : Box) (j : ℕ) : ℝ :=
  P.w * P.h / v0 P.w +
    ∑ d ∈ range (colIdx j),
      (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD P.w d

private def colEnds (P : Box) (j : ℕ) : ℝ :=
  ∑ k ∈ Ico J₀ j, vAt P.w k

def colS (P : Box) (j : ℕ) (C : Multiset Box) : ℝ :=
  colHeight P j - shortSum C + P.w - longSum C

def colR (P : Box) (j : ℕ) (C : Multiset Box) : ℝ :=
  colS P j C + colEnds P j

theorem columns_start {P : Box} (hp : ReservoirInput P) :
    ∃ C, Part {P} C ∧ Columns P J₀ C ∧ colR P J₀ C ≤ 0 ∧ colS P J₀ C ≤ 0 := by
  let k := ⌈P.w / U0⌉₊
  let c : Box := ⟨v0 P.w, P.h⟩
  let C := Multiset.replicate k c
  have hpw : 0 < P.w :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 T_pos)).trans_le hp.min_x
  have hph : 0 < P.h := hpw.trans_le hp.order
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hpw U0_pos)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hv : 0 < v0 P.w := v0_pos hp.min_x
  have hfit : (k : ℝ) * v0 P.w = P.w := mul_div_cancel₀ P.w hk'
  have hidx : colIdx J₀ = 0 :=
    (colIdx_eq_iff le_rfl).2 ⟨by simp, startCol_zero ▸ startCol_strictMono Nat.zero_lt_one⟩
  have hbase : P.w * P.h / v0 P.w = (k : ℝ) * P.h := by
    apply (div_eq_iff hv.ne').2
    calc
      P.w * P.h = ((k : ℝ) * v0 P.w) * P.h := by rw [hfit]
      _ = (k : ℝ) * P.h * v0 P.w := by ring
  have hshort : shortSum C = (k : ℝ) * P.h := by simp [shortSum, C, c, nsmul_eq_mul]
  have hlong : longSum C = P.w := by simpa [longSum, C, c, nsmul_eq_mul] using hfit
  have hS : colS P J₀ C = 0 := by
    simp [colS, colHeight, hidx, hbase, hshort, hlong]
  refine ⟨C, Part.split_equal hk hv.le hfit, ?_, ?_, hS.le⟩
  · intro u hu
    have he : u = c := Multiset.eq_of_mem_replicate hu
    subst u
    simpa [c, vAt, hidx] using hph
  · simp [colR, colEnds, hS]

theorem columns_fail {P : Box} {j : ℕ} {C E : Multiset Box}
    (hp : ReservoirInput P) (hj : J₀ ≤ j)
    (hl : longSum E ≤ shortSum C + longSum C + vAt P.w j)
    (hs : shortSum E ≤ shortSum C + longSum C) :
    colR P j C + longSum E ≤ 0.0075 ∧ colS P j C + shortSum E ≤ 0.003 := by
  have hheight : colHeight P j < 0.00297 := reservoir_height_budget hp.min_x hp.area (colIdx j)
  have hwidth : colEnds P (j + 1) < 0.00449 := reservoir_width_budget hp.min_x (j + 1)
  have hnext : colEnds P (j + 1) = colEnds P j + vAt P.w j := by
    unfold colEnds
    exact sum_Ico_succ_top hj _
  have hw := hp.order.trans hp.max_y
  constructor
  · unfold colR colS
    linarith only [hheight, hwidth, hnext, hw, hl, reservoir_long_side_budget]
  · unfold colS
    linarith only [hheight, hw, hs, reservoir_short_side_budget]

theorem columns_budget {P : Box} {j : ℕ} {C : Multiset Box}
    (hp : ReservoirInput P) (hj : J₀ ≤ j) (hc : Columns P j C) :
    colR P j C ≤ 0.0075 ∧ colS P j C ≤ 0.003 := by
  have hv := vAt_pos hp.min_x j
  have hS : 0 ≤ shortSum C := by
    apply Multiset.sum_nonneg
    intro z hz
    obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.mp hz
    exact (hc c hc').2.le
  have hR : 0 ≤ longSum C := by
    apply Multiset.sum_nonneg
    intro z hz
    obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.mp hz
    rw [(hc c hc').1]
    exact hv.le
  have hl : longSum 0 ≤ shortSum C + longSum C + vAt P.w j := by
    simp only [longSum, Multiset.map_zero, Multiset.sum_zero] at *
    linarith
  have hs : shortSum 0 ≤ shortSum C + longSum C := by
    simpa [shortSum] using add_nonneg hS hR
  simpa [longSum, shortSum] using columns_fail hp hj hl hs

private theorem area_columns {P : Box} {j : ℕ} {C : Multiset Box} (hc : Columns P j C) :
    area C = vAt P.w j * shortSum C := by
  induction C using Multiset.induction_on with
  | empty => simp [shortSum]
  | cons c C ih =>
    have hcw := (hc c (by simp)).1
    rw [area_cons, ih (fun a ha => hc a (Multiset.mem_cons_of_mem ha))]
    simp [shortSum, Box.area, hcw, mul_add]

private theorem bisect_columns {C : Multiset Box} {w : ℝ} (hw : 0 ≤ w)
    (hc : ∀ c ∈ C, c.w = w ∧ 0 < c.h) :
    ∃ F, Part C F ∧ (∀ f ∈ F, f.w = w / 2 ∧ 0 < f.h) ∧
      shortSum F = 2 * shortSum C ∧ longSum F = longSum C := by
  induction C using Multiset.induction_on with
  | empty =>
    refine ⟨0, Part.refl _, ?_, ?_, ?_⟩ <;> simp [shortSum, longSum]
  | cons c C ih =>
    obtain ⟨hcw, hch⟩ := hc c (by simp)
    obtain ⟨F, hpart, hF, hS, hR⟩ := ih fun a ha => hc a (Multiset.mem_cons_of_mem ha)
    let f : Box := ⟨w / 2, c.h⟩
    have hcut : Part {c} ({f} + {f}) := by
      exact Part.horizontal (b := c) (div_nonneg hw (by norm_num))
        (div_nonneg hw (by norm_num)) (by linarith only [hcw]) rfl
    refine ⟨{f} + {f} + F, ?_, ?_, ?_, ?_⟩
    · rw [← Multiset.singleton_add]
      exact hcut.parallel hpart
    · intro a ha
      simp only [Multiset.mem_add, Multiset.mem_singleton, or_self] at ha
      rcases ha with rfl | ha
      · exact ⟨rfl, hch⟩
      · exact hF a ha
    · simp [shortSum, f] at hS ⊢
      linarith only [hS]
    · simp [longSum, f, hcw] at hR ⊢
      linarith only [hR]

theorem columns_advance {P : Box} {j : ℕ} {C C' E : Multiset Box}
    (hp : ReservoirInput P) (hj : J₀ ≤ j) (hc' : Columns P j C')
    (hl : longSum E + shortSum C' + longSum C' ≤ shortSum C + longSum C + vAt P.w j)
    (hs : shortSum E + shortSum C' + longSum C' ≤ shortSum C + longSum C)
    (ha : area C' ≤ b (j + 1) / (1 - b (j + 1))) :
    ∃ F, Part C' F ∧ Columns P (j + 1) F ∧
      colR P j C + longSum E ≤ colR P (j + 1) F ∧
      colS P j C + shortSum E ≤ colS P (j + 1) F := by
  have hends : colEnds P (j + 1) = colEnds P j + vAt P.w j := by
    unfold colEnds
    exact sum_Ico_succ_top hj _
  by_cases hnext : j + 1 < startCol (colIdx j + 1)
  · have hheight : colHeight P (j + 1) = colHeight P j := by
      unfold colHeight
      rw [colIdx_succ hj, ite_eq_left hnext]
    refine ⟨C', Part.refl _, ?_, ?_, ?_⟩
    · simpa only [Columns, vAt_succ P.w hj, ite_eq_left hnext] using hc'
    · unfold colR colS
      linarith only [hheight, hends, hl]
    · unfold colS
      linarith only [hheight, hs]
  · have hv := vAt_pos hp.min_x j
    obtain ⟨F, hpart, hF, hshort, hlong⟩ := bisect_columns hv.le hc'
    have hboundary : startCol (colIdx j + 1) = j + 1 := by
      have h := colIdx_lt_next j
      omega
    let gain := (b (j + 1) / (1 - b (j + 1))) / vAt P.w j
    have hheight : colHeight P (j + 1) = colHeight P j + gain := by
      unfold colHeight gain
      rw [colIdx_succ hj, ite_eq_right hnext, sum_range_succ, hboundary, ← add_assoc]
      rfl
    have hgain : shortSum C' ≤ gain := by
      apply (le_div_iff₀ hv).2
      rw [mul_comm, ← area_columns hc']
      exact ha
    refine ⟨F, hpart, ?_, ?_, ?_⟩
    · simpa only [Columns, vAt_succ P.w hj, ite_eq_right hnext] using hF
    · unfold colR colS
      linarith only [hheight, hends, hshort, hlong, hgain, hl]
    · unfold colS
      linarith only [hheight, hshort, hlong, hgain, hs]

end HR

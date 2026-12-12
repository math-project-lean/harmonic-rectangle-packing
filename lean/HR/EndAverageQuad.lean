import HR.EndAveragePotential

open MeasureTheory intervalIntegral Set
open scoped BigOperators

namespace HR

private def affineOnOpenInterval (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ A C : ℝ, ∀ t ∈ Ioo u v, f t = A * t + C

private def affineOffBreakpoints (B : Finset ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, a ≤ u → v ≤ b → u < v →
    (∀ c ∈ B, c ∉ Ioo u v) → affineOnOpenInterval f u v

/-- Midpoint selection depends only on the breakpoints, so it integrates every
function affine between them with the same nodes and weights. -/
private theorem exists_midpoint_quadrature (B : Finset ℝ) (a b : ℝ) (hab : a < b) :
    ∃ pts : Finset ℝ, ∃ weight : ℝ → ℝ,
      (∑ t ∈ pts, weight t) = b - a ∧
      (∀ t ∈ pts, 0 < weight t ∧ t ∈ Ioo a b ∧ t ∉ B) ∧
      ∀ f : ℝ → ℝ, IntervalIntegrable f volume a b → affineOffBreakpoints B a b f →
        (∑ t ∈ pts, weight t * f t) = ∫ t in a..b, f t := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    let m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    refine ⟨{m}, fun _ => b - a, by simp, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton] at ht
      subst t
      exact ⟨sub_pos.mpr hab, hm, by simp⟩
    · intro f _ hAff
      obtain ⟨A, C, heq⟩ := hAff a b le_rfl le_rfl hab (by simp)
      have hInt : (∫ t in a..b, f t) = ∫ t in a..b, (A * t + C) :=
        integral_congr_Ioo_of_le hab.le heq
      have hlinear : IntervalIntegrable (fun t : ℝ => A * t) volume a b :=
        (continuous_const.mul continuous_id).intervalIntegrable a b
      rw [Finset.sum_singleton, hInt, heq m hm,
        intervalIntegral.integral_add hlinear intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      dsimp [m]
      ring
  | @insert c B hcB ih =>
    by_cases hc : c ∈ Ioo a b
    · obtain ⟨pts₁, weight₁, hsum₁, hpts₁, hquad₁⟩ := ih a c hc.1
      obtain ⟨pts₂, weight₂, hsum₂, hpts₂, hquad₂⟩ := ih c b hc.2
      let weight (t : ℝ) := if t ∈ pts₁ then weight₁ t else weight₂ t
      have hdisj : Disjoint pts₁ pts₂ := by
        apply Finset.disjoint_left.mpr
        intro t ht₁ ht₂
        exact (not_lt.mpr (hpts₂ t ht₂).2.1.1.le) (hpts₁ t ht₁).2.1.2
      have hw₁ (t : ℝ) (ht : t ∈ pts₁) : weight t = weight₁ t := by simp [weight, ht]
      have hw₂ (t : ℝ) (ht : t ∈ pts₂) : weight t = weight₂ t := by
        have ht' : t ∉ pts₁ := fun h => Finset.disjoint_left.mp hdisj h ht
        simp [weight, ht']
      refine ⟨pts₁ ∪ pts₂, weight, ?_, ?_, ?_⟩
      · rw [Finset.sum_union hdisj, Finset.sum_congr rfl hw₁,
          Finset.sum_congr rfl hw₂, hsum₁, hsum₂]
        ring
      · intro t ht
        rcases Finset.mem_union.mp ht with ht | ht
        · obtain ⟨hp, hmem, hnot⟩ := hpts₁ t ht
          refine ⟨(hw₁ t ht).symm ▸ hp, ⟨hmem.1, hmem.2.trans hc.2⟩, ?_⟩
          simp [Finset.mem_insert, hmem.2.ne, hnot]
        · obtain ⟨hp, hmem, hnot⟩ := hpts₂ t ht
          refine ⟨(hw₂ t ht).symm ▸ hp, ⟨hc.1.trans hmem.1, hmem.2⟩, ?_⟩
          simp [Finset.mem_insert, hmem.1.ne', hnot]
      · intro f hI hAff
        have ha₁ : affineOffBreakpoints B a c f := by
          intro u v hu hv huv hB
          apply hAff u v hu (hv.trans hc.2.le) huv
          intro d hd hmem
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact (not_lt.mpr hv) hmem.2
          · exact hB d hd hmem
        have ha₂ : affineOffBreakpoints B c b f := by
          intro u v hu hv huv hB
          apply hAff u v (hc.1.le.trans hu) hv huv
          intro d hd hmem
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact (not_lt.mpr hu) hmem.1
          · exact hB d hd hmem
        have hI₁ : IntervalIntegrable f volume a c := hI.mono_set (by
          rw [uIcc_of_le hc.1.le, uIcc_of_le hab.le]
          intro t ht
          exact ⟨ht.1, ht.2.trans hc.2.le⟩)
        have hI₂ : IntervalIntegrable f volume c b := hI.mono_set (by
          rw [uIcc_of_le hc.2.le, uIcc_of_le hab.le]
          intro t ht
          exact ⟨hc.1.le.trans ht.1, ht.2⟩)
        rw [Finset.sum_union hdisj,
          Finset.sum_congr rfl (fun t ht => congrArg (fun e => e * f t) (hw₁ t ht)),
          Finset.sum_congr rfl (fun t ht => congrArg (fun e => e * f t) (hw₂ t ht)),
          hquad₁ f hI₁ ha₁, hquad₂ f hI₂ ha₂, integral_add_adjacent_intervals hI₁ hI₂]
    · obtain ⟨pts, weight, hsum, hpts, hquad⟩ := ih a b hab
      refine ⟨pts, weight, hsum, ?_, ?_⟩
      · intro t ht
        obtain ⟨hp, hmem, hnot⟩ := hpts t ht
        refine ⟨hp, hmem, ?_⟩
        intro h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hc hmem
        · exact hnot h
      · intro f hI hAff
        apply hquad f hI
        intro u v hu hv huv hB
        apply hAff u v hu hv huv
        intro d hd hmem
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hc ⟨hu.trans_lt hmem.1, hmem.2.trans_le hv⟩
        · exact hB d hd hmem

private noncomputable def rowBreakpoints (F : Finset ℝ) (w s : ℝ) : Finset ℝ :=
  (F.image fun x => x / s) ∪ ((Finset.range 168).image fun n : ℕ => w / ((n : ℝ) * s))

private noncomputable def splitBreakpoints (F : Finset ℝ) (w s : ℝ) : Finset ℝ :=
  rowBreakpoints F w s ∪ (rowBreakpoints F w s).image (fun t => 1 - t)

private theorem threshold_constant {u v c t m : ℝ} (hc : c ∉ Ioo u v)
    (ht : t ∈ Ioo u v) (hm : m ∈ Ioo u v) :
    (c < t ↔ c < m) ∧ (c ≤ t ↔ c ≤ m) ∧ (t ≤ c ↔ m ≤ c) := by
  by_cases hl : c ≤ u
  · have ht' := hl.trans_lt ht.1
    have hm' := hl.trans_lt hm.1
    simp [ht', hm', ht'.le, hm'.le, not_le.mpr ht', not_le.mpr hm']
  · have hr : v ≤ c := le_of_not_gt (fun h => hc ⟨lt_of_not_ge hl, h⟩)
    have ht' := ht.2.trans_le hr
    have hm' := hm.2.trans_le hr
    simp [ht'.le, hm'.le, not_lt.mpr ht'.le, not_lt.mpr hm'.le,
      not_le.mpr ht', not_le.mpr hm']

private theorem floor_ratio_le {w s t : ℝ} (hs : 0 < s) (hw20 : w ≤ 20 * s)
    (ht : 0.12 ≤ t) : ⌊w / (t * s)⌋₊ ≤ 167 := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 0.12).trans_le ht
  apply Nat.floor_le_of_le
  rw [Nat.cast_ofNat, div_le_iff₀ (mul_pos ht0 hs)]
  have h := mul_le_mul_of_nonneg_right ht hs.le
  nlinarith only [hw20, h, hs]

private theorem floor_ratio_constant {F : Finset ℝ} {w s u v t m : ℝ}
    (hs : 0 < s) (hw20 : w ≤ 20 * s) (hu : 0.12 ≤ u)
    (hB : ∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v)
    (ht : t ∈ Ioo u v) (hm : m ∈ Ioo u v) :
    ⌊w / (t * s)⌋₊ = ⌊w / (m * s)⌋₊ := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 0.12).trans_le (hu.trans ht.1.le)
  have hm0 : 0 < m := (by norm_num : (0 : ℝ) < 0.12).trans_le (hu.trans hm.1.le)
  have ht167 := floor_ratio_le hs hw20 (hu.trans ht.1.le)
  have hm167 := floor_ratio_le hs hw20 (hu.trans hm.1.le)
  have hcmp (n : ℕ) (hn : n ≠ 0) (hn' : n ≤ 167) :
      n ≤ ⌊w / (t * s)⌋₊ ↔ n ≤ ⌊w / (m * s)⌋₊ := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let c := w / ((n : ℝ) * s)
    have hc : c ∈ rowBreakpoints F w s :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
    have hApp {y : ℝ} (hy : 0 < y) : n ≤ ⌊w / (y * s)⌋₊ ↔ y ≤ c := by
      rw [Nat.le_floor_iff' hn, le_div_iff₀ (mul_pos hy hs), le_div_iff₀ (mul_pos hn0 hs)]
      rw [mul_left_comm]
    rw [hApp ht0, hApp hm0]
    exact (threshold_constant (hB c hc) ht hm).2.2
  apply le_antisymm
  · by_cases h : ⌊w / (t * s)⌋₊ = 0
    · omega
    · exact (hcmp _ h ht167).mp le_rfl
  · by_cases h : ⌊w / (m * s)⌋₊ = 0
    · omega
    · exact (hcmp _ h hm167).mpr le_rfl

private theorem endCharge_affine_on_row {F : Finset ℝ} {w s x z L u v : ℝ}
    (hs : 0 < s) (hw20 : w ≤ 20 * s) (hx : x ∈ F) (hz : z ∈ F)
    (hu : 0.12 ≤ u) (huv : u < v)
    (hB : ∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v) :
    affineOnOpenInterval (fun t => endCharge x z L w (t * s)) u v := by
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let k := ⌊w / (m * s)⌋₊
  have hxB : x / s ∈ rowBreakpoints F w s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hzB : z / s ∈ rowBreakpoints F w s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  refine ⟨(if x ≤ m * s then (2.55 - 1.90 * (k : ℝ)) * s else 0),
    (if x < m * s ∧ m * s ≤ z then w / L else 0) + (if x ≤ m * s then 1.90 * w else 0), ?_⟩
  intro t ht
  have hxc := threshold_constant (hB (x / s) hxB) ht hm
  have hzc := threshold_constant (hB (z / s) hzB) ht hm
  simp only [div_lt_iff₀ hs, div_le_iff₀ hs, le_div_iff₀ hs] at hxc hzc
  have hwin : (x < t * s ∧ t * s ≤ z) ↔ (x < m * s ∧ m * s ≤ z) :=
    and_congr hxc.1 hzc.2.2
  have hk : ⌊w / (t * s)⌋₊ = k := floor_ratio_constant hs hw20 hu hB ht hm
  simp only [endCharge, hwin, hxc.2.1]
  by_cases h : x ≤ m * s
  · simp [h, endD, remCost, hk]
    ring
  · simp [h]

private theorem endD_affine_on_row {F : Finset ℝ} {w s u v : ℝ}
    (hs : 0 < s) (hw20 : w ≤ 20 * s) (hu : 0.12 ≤ u) (huv : u < v)
    (hB : ∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v) :
    affineOnOpenInterval (fun t => endD (t * s) w) u v := by
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let k := ⌊w / (m * s)⌋₊
  refine ⟨(2.55 - 1.90 * (k : ℝ)) * s, 1.90 * w, ?_⟩
  intro t ht
  change endD (t * s) w = _
  have hk : ⌊w / (t * s)⌋₊ = k := floor_ratio_constant hs hw20 hu hB ht hm
  rw [endD, remCost, hk]
  ring

private theorem endWindow_affine_on_row {F : Finset ℝ} {w s x z u v : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (hx : x ∈ F) (hz : z ∈ F) (huv : u < v)
    (hB : ∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v)
    (hf : affineOnOpenInterval (fun t => f (t * s)) u v) :
    affineOnOpenInterval (fun t => if x < t * s ∧ t * s ≤ z then f (t * s) else 0) u v := by
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hxB : x / s ∈ rowBreakpoints F w s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hzB : z / s ∈ rowBreakpoints F w s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  have hwin (t : ℝ) (ht : t ∈ Ioo u v) :
      (x < t * s ∧ t * s ≤ z) ↔ (x < m * s ∧ m * s ≤ z) := by
    have hxc := (threshold_constant (hB (x / s) hxB) ht hm).1
    have hzc := (threshold_constant (hB (z / s) hzB) ht hm).2.2
    simpa only [div_lt_iff₀ hs, le_div_iff₀ hs] using and_congr hxc hzc
  by_cases h : x < m * s ∧ m * s ≤ z
  · obtain ⟨A, C, heq⟩ := hf
    exact ⟨A, C, fun t ht => by simpa only [hwin t ht, ite_eq_left h] using heq t ht⟩
  · exact ⟨0, 0, fun t ht => by simp [hwin t ht, h]⟩

private theorem endPair_affine {F : Finset ℝ} {w s : ℝ} {g : ℝ → ℝ}
    (hg : ∀ u v, 0.12 ≤ u → u < v →
      (∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v) → affineOnOpenInterval g u v) :
    affineOffBreakpoints (splitBreakpoints F w s) (0.12 : ℝ) 0.88
      (fun t => g t + g (1 - t)) := by
  intro u v hu hv huv hB
  have hB₁ (c : ℝ) (hc : c ∈ rowBreakpoints F w s) : c ∉ Ioo u v :=
    hB c (Finset.mem_union_left _ hc)
  have hB₂ (c : ℝ) (hc : c ∈ rowBreakpoints F w s) : c ∉ Ioo (1 - v) (1 - u) := by
    have hB' : 1 - c ∈ splitBreakpoints F w s :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
    intro hc'
    exact hB (1 - c) hB' ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  obtain ⟨A, C, h₁⟩ := hg u v hu huv hB₁
  obtain ⟨B, D, h₂⟩ := hg (1 - v) (1 - u) (by linarith) (by linarith) hB₂
  refine ⟨A - B, C + B + D, ?_⟩
  intro t ht
  have ht' : 1 - t ∈ Ioo (1 - v) (1 - u) :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  change g t + g (1 - t) = _
  rw [h₁ t ht, h₂ (1 - t) ht']
  ring

/-- The nodes and weights reproduce the uniform average of a payoff on both rows. -/
def endAveragePairExact (pts : Finset ℝ) (prob : ℝ → ℝ) (s : ℝ) (f : ℝ → ℝ) : Prop :=
  (∑ t ∈ pts, prob t * (f (t * s) + f ((1 - t) * s))) =
    (∫ t in (0.12 : ℝ)..0.88, (f (t * s) + f ((1 - t) * s))) / 0.76

/-- The same boundary-avoiding distribution integrates all combined charges and
also the window width and window potential separately. -/
theorem exists_endAverage_components (F : Finset ℝ) (w s : ℝ)
    (hs : 0 < s) (hw : s ≤ w) (hw20 : w ≤ 20 * s) :
    ∃ pts : Finset ℝ, ∃ prob : ℝ → ℝ,
      (∑ t ∈ pts, prob t) = 1 ∧
      (∀ t ∈ pts, 0 < prob t ∧ t ∈ Ioo (0.12 : ℝ) 0.88 ∧
        t * s ∉ F ∧ (1 - t) * s ∉ F) ∧
      ∀ x ∈ F, ∀ z ∈ F,
        (∀ L : ℝ, endAveragePairExact pts prob s (endCharge x z L w)) ∧
          endAveragePairExact pts prob s (fun h => if x < h ∧ h ≤ z then w else 0) ∧
          endAveragePairExact pts prob s (fun h => if x < h ∧ h ≤ z then endD h w else 0) := by
  obtain ⟨pts, weight, hsum, hpts, hquad⟩ :=
    exists_midpoint_quadrature (splitBreakpoints F w s) 0.12 0.88 (by norm_num)
  let prob (t : ℝ) := weight t / 0.76
  have hExact (f : ℝ → ℝ)
      (hi : IntervalIntegrable (fun t => f (t * s) + f ((1 - t) * s)) volume (0.12 : ℝ) 0.88)
      (ha : affineOffBreakpoints (splitBreakpoints F w s) (0.12 : ℝ) 0.88
        (fun t => f (t * s) + f ((1 - t) * s))) :
      endAveragePairExact pts prob s f := by
    let g (t : ℝ) := f (t * s) + f ((1 - t) * s)
    change (∑ t ∈ pts, (weight t / 0.76) * g t) = (∫ t in (0.12 : ℝ)..0.88, g t) / 0.76
    rw [← hquad g hi ha, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    ring
  refine ⟨pts, prob, ?_, ?_, ?_⟩
  · dsimp [prob]
    rw [← Finset.sum_div, hsum]
    norm_num
  · intro t ht
    obtain ⟨hw0, hmem, hB⟩ := hpts t ht
    refine ⟨div_pos hw0 (by norm_num), hmem, ?_, ?_⟩
    · intro htF
      have hd : t * s / s ∈ rowBreakpoints F w s :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ htF)
      rw [mul_div_cancel_right₀ _ hs.ne'] at hd
      exact hB (Finset.mem_union_left _ hd)
    · intro htF
      have hd : (1 - t) * s / s ∈ rowBreakpoints F w s :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ htF)
      rw [mul_div_cancel_right₀ _ hs.ne'] at hd
      have hd' : 1 - (1 - t) ∈ splitBreakpoints F w s :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
      exact hB (by simpa using hd')
  · intro x hx z hz
    have hWin (f : ℝ → ℝ)
        (hi : IntervalIntegrable (fun t => f (t * s)) volume (0.12 : ℝ) 0.88)
        (ha : ∀ u v, 0.12 ≤ u → u < v →
          (∀ c ∈ rowBreakpoints F w s, c ∉ Ioo u v) →
            affineOnOpenInterval (fun t => f (t * s)) u v) :
        endAveragePairExact pts prob s (fun h => if x < h ∧ h ≤ z then f h else 0) := by
      apply hExact _ (intervalIntegrable_endWindow x z s hi)
      exact endPair_affine (fun u v hu huv hB => endWindow_affine_on_row hs hx hz huv hB
        (ha u v hu huv hB))
    refine ⟨?_, ?_, ?_⟩
    · intro L
      exact hExact (endCharge x z L w) (intervalIntegrable_endCharge_pair x z L w s hs hw)
        (endPair_affine (fun _ _ hu huv hB =>
          endCharge_affine_on_row (L := L) hs hw20 hx hz hu huv hB))
    · apply hWin (fun _ => w) intervalIntegrable_const
      intro _ _ _ _ _
      exact ⟨0, w, fun _ _ => by simp⟩
    · exact hWin (fun h => endD h w) (intervalIntegrable_endD_mul w s hs hw)
        (fun _ _ hu huv hB => endD_affine_on_row hs hw20 hu huv hB)

/-- One finite probability distribution gives all the requested uniform charge
averages and avoids every prescribed height boundary for both rows. -/
theorem exists_endAverage_quadrature (F : Finset ℝ) (w s : ℝ)
    (hs : 0 < s) (hw : s ≤ w) (hw20 : w ≤ 20 * s) :
    ∃ pts : Finset ℝ, ∃ prob : ℝ → ℝ,
      (∑ t ∈ pts, prob t) = 1 ∧
      (∀ t ∈ pts, 0 < prob t ∧ t ∈ Ioo (0.12 : ℝ) 0.88 ∧
        t * s ∉ F ∧ (1 - t) * s ∉ F) ∧
      ∀ x ∈ F, ∀ z ∈ F, ∀ L : ℝ,
        (∑ t ∈ pts, prob t *
          (endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))) =
        (∫ t in (0.12 : ℝ)..0.88,
          (endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))) / 0.76 := by
  obtain ⟨pts, prob, hsum, hpts, h⟩ := exists_endAverage_components F w s hs hw hw20
  exact ⟨pts, prob, hsum, hpts, fun x hx z hz L => (h x hx z hz).1 L⟩

end HR
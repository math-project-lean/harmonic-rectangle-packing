import HR.EndAverage

open MeasureTheory intervalIntegral Set

namespace HR

noncomputable def endD (h w : ℝ) : ℝ :=
  2.55 * h + 1.90 * remCost w h

noncomputable def endCharge (x z L w h : ℝ) : ℝ :=
  (if x < h ∧ h ≤ z then w / L else 0) + (if x ≤ h then endD h w else 0)

noncomputable def EPotential (x W s : ℝ) : ℝ :=
  if x ≤ s then 2.55 * W + 1.90 * s else 0

private theorem intervalIntegrable_endCutoff {f : ℝ → ℝ} {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {t | P t})
    (hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88) :
    IntervalIntegrable (fun t => if P t then f t else 0) volume (0.12 : ℝ) 0.88 := by
  have heq : (fun t => if P t then f t else 0) = {t | P t}.indicator f := by
    funext t
    simp only [indicator_apply, mem_ofPred_eq]
  rw [heq]
  exact ⟨hf.1.indicator hP, hf.2.indicator hP⟩

private theorem intervalIntegrable_endPair {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88) :
    IntervalIntegrable (fun t => f t + f (1 - t)) volume (0.12 : ℝ) 0.88 := by
  apply hf.add
  convert hf.symm.comp_sub_left 1 using 1 <;> norm_num

private noncomputable def endWindowPair (x z L w s t : ℝ) : ℝ :=
  (if x < t * s ∧ t * s ≤ z then w / L else 0) +
    (if x < (1 - t) * s ∧ (1 - t) * s ≤ z then w / L else 0)

private noncomputable def endGatedPair (f : ℝ → ℝ) (x s t : ℝ) : ℝ :=
  (if x ≤ t * s then f (t * s) else 0) +
    (if x ≤ (1 - t) * s then f ((1 - t) * s) else 0)

theorem intervalIntegrable_endWindow {f : ℝ → ℝ} (x z s : ℝ)
    (hf : IntervalIntegrable (fun t => f (t * s)) volume (0.12 : ℝ) 0.88) :
    IntervalIntegrable (fun t =>
      (if x < t * s ∧ t * s ≤ z then f (t * s) else 0) +
      (if x < (1 - t) * s ∧ (1 - t) * s ≤ z then f ((1 - t) * s) else 0))
      volume (0.12 : ℝ) 0.88 := by
  apply intervalIntegrable_endPair (f := fun t =>
    if x < t * s ∧ t * s ≤ z then f (t * s) else 0)
  apply intervalIntegrable_endCutoff _ hf
  have hm : Measurable (fun t : ℝ => t * s) := measurable_id.mul measurable_const
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

private theorem intervalIntegrable_endWindowPair (x z L w s : ℝ) :
    IntervalIntegrable (endWindowPair x z L w s) volume (0.12 : ℝ) 0.88 :=
  intervalIntegrable_endWindow (f := fun _ => w / L) x z s intervalIntegrable_const

private theorem intervalIntegrable_endGatedPair {f : ℝ → ℝ} {x s : ℝ}
    (hf : IntervalIntegrable (fun t => f (t * s)) volume (0.12 : ℝ) 0.88) :
    IntervalIntegrable (endGatedPair f x s) volume (0.12 : ℝ) 0.88 := by
  apply intervalIntegrable_endPair (f := fun t => if x ≤ t * s then f (t * s) else 0)
  exact intervalIntegrable_endCutoff (measurableSet_le measurable_const (by fun_prop)) hf

private theorem intervalIntegrable_remCost_mul {w s : ℝ} (hs : 0 < s) (hw : s ≤ w) :
    IntervalIntegrable (fun t => remCost w (t * s)) volume (0.12 : ℝ) 0.88 := by
  refine intervalIntegrable_remCost_comp (hs.le.trans hw) (by norm_num) (by fun_prop) ?_
  intro t ht
  exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 0.12).trans ht.1.le) hs.le

theorem intervalIntegrable_endD_mul (w s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    IntervalIntegrable (fun t => endD (t * s) w) volume (0.12 : ℝ) 0.88 :=
  ((continuous_id.mul continuous_const).intervalIntegrable 0.12 0.88 |>.const_mul 2.55).add
    ((intervalIntegrable_remCost_mul hs hw).const_mul 1.90)

private theorem endCharge_pair_eq (x z L w s t : ℝ) :
    endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s) =
      endWindowPair x z L w s t +
        (2.55 * endGatedPair id x s t + 1.90 * endGatedPair (remCost w) x s t) := by
  unfold endCharge endD endWindowPair endGatedPair
  by_cases h₁ : x ≤ t * s <;> by_cases h₂ : x ≤ (1 - t) * s <;> simp [h₁, h₂] <;> ring

theorem intervalIntegrable_endCharge_pair (x z L w s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    IntervalIntegrable
      (fun t => endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))
      volume (0.12 : ℝ) 0.88 := by
  have hh : IntervalIntegrable (endGatedPair id x s) volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_endGatedPair ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  have hr : IntervalIntegrable (endGatedPair (remCost w) x s) volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_endGatedPair (intervalIntegrable_remCost_mul hs hw)
  simp only [endCharge_pair_eq]
  exact (intervalIntegrable_endWindowPair x z L w s).add
    ((hh.const_mul 2.55).add (hr.const_mul 1.90))

private theorem integral_endCharge_pair (x z L w s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    (∫ t in (0.12 : ℝ)..0.88,
      (endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))) =
      (∫ t in (0.12 : ℝ)..0.88, endWindowPair x z L w s t) +
        (2.55 * (∫ t in (0.12 : ℝ)..0.88, endGatedPair id x s t) +
          1.90 * (∫ t in (0.12 : ℝ)..0.88, endGatedPair (remCost w) x s t)) := by
  have hh : IntervalIntegrable (endGatedPair id x s) volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_endGatedPair ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  have hr : IntervalIntegrable (endGatedPair (remCost w) x s) volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_endGatedPair (intervalIntegrable_remCost_mul hs hw)
  simp only [endCharge_pair_eq]
  rw [intervalIntegral.integral_add (intervalIntegrable_endWindowPair x z L w s)
      ((hh.const_mul 2.55).add (hr.const_mul 1.90)),
    intervalIntegral.integral_add (hh.const_mul 2.55) (hr.const_mul 1.90),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem endHeightRatio_bounds {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ 0.88) :
    0 ≤ endHeightRatio t ∧ endHeightRatio t ≤ 1 ∧
      endHeightRatio t ≤ 1 - (t ^ 2 - 0.12 ^ 2) / 0.76 := by
  by_cases hta : t ≤ 0.12
  · rw [endHeightRatio, ite_eq_left hta]
    refine ⟨zero_le_one, le_rfl, ?_⟩
    have hs : t ^ 2 ≤ (0.12 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hta) (add_nonneg ht (by norm_num : (0 : ℝ) ≤ 0.12))]
    have hdiff := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by norm_num : (0 : ℝ) ≤ 0.76)
    linarith only [hdiff]
  · rw [endHeightRatio, ite_eq_right hta, ite_eq_left htb]
    have hs : t ^ 2 ≤ (0.88 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htb) (add_nonneg ht (by norm_num : (0 : ℝ) ≤ 0.88))]
    have hs' : (0.12 : ℝ) ^ 2 ≤ t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hta))
        (add_nonneg ht (by norm_num : (0 : ℝ) ≤ 0.12))]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hs) (by norm_num)
    · constructor
      · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.76)).2
        nlinarith only [hs']
      · have heq : ((0.88 : ℝ) ^ 2 - t ^ 2) / 0.76 =
            1 - (t ^ 2 - 0.12 ^ 2) / 0.76 := by ring
        exact heq.le

private theorem endCharge_integral_zero {x z L w s : ℝ} (hs : 0 < s)
    (hx : 0.88 * s < x) :
    (∫ t in (0.12 : ℝ)..0.88,
      (endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))) = 0 := by
  calc
    _ = ∫ _t in (0.12 : ℝ)..0.88, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0.12 : ℝ) ≤ 0.88)] at ht
      have h₁ := ((mul_le_mul_of_nonneg_right ht.2 hs.le).trans_lt hx)
      have h₂ := ((mul_le_mul_of_nonneg_right
        (show 1 - t ≤ (0.88 : ℝ) by linarith [ht.1]) hs.le).trans_lt hx)
      simp [endCharge, not_lt.mpr h₁.le, not_lt.mpr h₂.le, not_le.mpr h₁, not_le.mpr h₂]
    _ = _ := intervalIntegral.integral_zero

private theorem endPotential_numeric {t r s W : ℝ} (ht : t ≤ 0.88) (hs : 0 ≤ s)
    (hsW : s ≤ W) (hr : r ≤ 1) (hr' : r ≤ 1 - (t ^ 2 - 0.12 ^ 2) / 0.76) :
    2.64 * t * W + (2.55 * r + 1.90 * min 0.58 r) * (s + W / 20) +
      2 * (2.55 + 1.90) * 0.00135 * W ≤ 2.55 * W + 1.90 * s := by
  have hW : 0 ≤ W := hs.trans hsW
  let U : ℝ := 2.55 * r + 1.90 * 0.58
  let B : ℝ := 2.55 * r + 1.90 * min 0.58 r
  have hBU : B ≤ U := by dsimp [B, U]; linarith [min_le_left (0.58 : ℝ) r]
  have hU : U ≤ 2.55 + 1.90 * 0.58 := by dsimp [U]; linarith
  have h0 : 2.64 * t + 0.194615 ≤ (2.55 : ℝ) := by linarith
  have h1 : 2.64 * t + 0.194615 + U ≤ (2.55 + 1.90 : ℝ) := by
    dsimp [U]
    have hrPoly : 0.76 * r ≤ 0.76 - (t ^ 2 - 0.12 ^ 2) := by
      convert mul_le_mul_of_nonneg_left hr' (by norm_num : (0 : ℝ) ≤ 0.76) using 1
      ring
    have hsq := sq_nonneg (t - (2.64 * 0.76 / (2 * 2.55) : ℝ))
    ring_nf at hrPoly hsq ⊢
    nlinarith only [hrPoly, hsq]
  have ha := mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hsW)
  have hb := mul_le_mul_of_nonneg_right h1 hs
  have hc := mul_le_mul_of_nonneg_right hBU (add_nonneg hs (div_nonneg hW (by norm_num : (0 : ℝ) ≤ 20)))
  have hd := mul_le_mul_of_nonneg_right hU (div_nonneg hW (by norm_num : (0 : ℝ) ≤ 20))
  change 2.64 * t * W + B * (s + W / 20) +
    2 * (2.55 + 1.90) * 0.00135 * W ≤ _
  nlinarith only [ha, hb, hc, hd]

/-- The uniform average of both row charges, plus the error terms in (15),
is paid by the input end piece's potential. -/
theorem mean_endCharge_le_potential
    (x z L w W s : ℝ) (p : ℕ) (hs : 0 < s) (hsW : s ≤ W)
    (hw : s ≤ w) (hW : W = (p : ℝ) * w) (hps : (p : ℝ) * s ≤ s + W / 20)
    (hx : 0 < x) (hxz : x ≤ z) (hL : 0 < L) (hwindow : z - x ≤ 1.0007 * x * L) :
    (p : ℝ) * (∫ t in (0.12 : ℝ)..0.88,
      (endCharge x z L w (t * s) + endCharge x z L w ((1 - t) * s))) / 0.76 +
      (if x ≤ s then 2 * (2.55 + 1.90) * 0.00135 * W else 0) ≤ EPotential x W s := by
  by_cases hsmall : (0.88 : ℝ) * s < x
  · rw [endCharge_integral_zero hs hsmall, mul_zero, zero_div, zero_add]
    by_cases hxs : x ≤ s
    · rw [EPotential, ite_eq_left hxs, ite_eq_left hxs]
      linarith [hsW]
    · rw [EPotential, ite_eq_right hxs, ite_eq_right hxs]
  · have hxs : x ≤ s := by linarith
    rw [EPotential, ite_eq_left hxs, ite_eq_left hxs]
    let t := x / s
    let r := endHeightRatio t
    let B : ℝ := 2.55 * r + 1.90 * min 0.58 r
    have ht : 0 ≤ t := div_nonneg hx.le hs.le
    have htb : t ≤ 0.88 := (div_le_iff₀ hs).2 (le_of_not_gt hsmall)
    obtain ⟨hr0, hr1, hr2⟩ := endHeightRatio_bounds ht htb
    have hB : 0 ≤ B := by
      have hm : 0 ≤ min (0.58 : ℝ) r := le_min (by norm_num) hr0
      dsimp [B]
      positivity
    have hw0 : 0 ≤ w := hs.le.trans hw
    have hwin :
        (∫ u in (0.12 : ℝ)..0.88, endWindowPair x z L w s u) ≤ 0.76 * (2.64 * t * w) := by
      have hbound : 2 * (z - x) * w / (s * L) ≤ 0.76 * (2.64 * t * w) := by
        apply (div_le_iff₀ (mul_pos hs hL)).2
        have htprod : t * s = x := div_mul_cancel₀ x hs.ne'
        have h1 := mul_le_mul_of_nonneg_right hwindow hw0
        have h2 := mul_nonneg hx.le (mul_nonneg hL.le hw0)
        calc
          2 * (z - x) * w ≤ (2 * 1.0007) * x * L * w := by linarith only [h1]
          _ ≤ (0.76 * 2.64) * x * L * w := by nlinarith only [h2]
          _ = 0.76 * (2.64 * t * w) * (s * L) := by
            rw [← htprod]
            ring
      exact (mean_endWindow_le x z w s L hs hw0 hL hxz).trans hbound
    have hheight :
        (∫ u in (0.12 : ℝ)..0.88, endGatedPair id x s u) = 0.76 * (s * r) :=
      mean_endHeight x s hs
    have hrem :
        (∫ u in (0.12 : ℝ)..0.88, endGatedPair (remCost w) x s u) ≤
          0.76 * (s * min 0.58 r) := mean_truncated_remCost_le w x s hs hw
    have hInt :
        (∫ u in (0.12 : ℝ)..0.88,
          (endCharge x z L w (u * s) + endCharge x z L w ((1 - u) * s))) ≤
          0.76 * (2.64 * t * w + B * s) := by
      rw [integral_endCharge_pair x z L w s hs hw, hheight]
      dsimp [B]
      nlinarith only [hwin, hrem]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hpInt := mul_le_mul_of_nonneg_left hInt hp0
    have hsum : (p : ℝ) * (0.76 * (2.64 * t * w + B * s)) / 0.76 ≤
        2.64 * t * W + B * (s + W / 20) := by
      rw [hW]
      have hpB := mul_le_mul_of_nonneg_left hps hB
      rw [hW] at hpB
      calc
        _ = 2.64 * t * ((p : ℝ) * w) + B * ((p : ℝ) * s) := by ring
        _ ≤ _ := add_le_add le_rfl hpB
    have hstep := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 0.76)).2 hpInt
    have hfinal := endPotential_numeric htb hs.le hsW hr1 hr2
    exact (add_le_add (hstep.trans hsum) le_rfl).trans hfinal

end HR
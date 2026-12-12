import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory intervalIntegral Set Filter
open scoped Topology
open scoped BigOperators

namespace HR

noncomputable def remCost (w h : ℝ) : ℝ :=
  w - h * (⌊w / h⌋₊ : ℝ)

theorem remCost_eq_fract_mul {w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h) :
    remCost w h = h * Int.fract (w / h) := by
  rw [remCost, Int.fract, ← Int.natCast_floor_eq_floor (div_nonneg hw hh.le),
    Int.cast_natCast, mul_sub, mul_div_cancel₀ w hh.ne']

theorem remCost_nonneg {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    0 ≤ remCost w h := by
  rcases hh.eq_or_lt with rfl | hh
  · simpa [remCost] using hw
  exact (remCost_eq_fract_mul hw hh).symm ▸ mul_nonneg hh.le (Int.fract_nonneg _)

theorem remCost_le_height {w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h) :
    remCost w h ≤ h := by
  rw [remCost_eq_fract_mul hw hh]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Int.fract_lt_one (w / h)).le hh.le

private theorem remCost_le_width (w : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    remCost w h ≤ w := by
  exact sub_le_self _ (mul_nonneg hh (Nat.cast_nonneg _))

theorem measurable_remCost (w : ℝ) : Measurable (remCost w) := by
  unfold remCost
  have hf : Measurable (fun h : ℝ => ⌊w / h⌋₊) :=
    (measurable_const.div measurable_id).nat_floor
  exact measurable_const.sub (measurable_id.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hf))

private theorem intervalIntegrable_of_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : Measurable f) (hbound : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hbound))

theorem intervalIntegrable_remCost_comp {w a b : ℝ} {h : ℝ → ℝ}
    (hw : 0 ≤ w) (hab : a ≤ b) (hm : Measurable h) (hh : ∀ t ∈ Ioc a b, 0 ≤ h t) :
    IntervalIntegrable (fun t => remCost w (h t)) volume a b := by
  apply intervalIntegrable_of_bound hab ((measurable_remCost w).comp hm) (C := w)
  intro t ht
  change ‖remCost w (h t)‖ ≤ w
  rw [Real.norm_of_nonneg (remCost_nonneg hw (hh t ht))]
  exact remCost_le_width w (hh t ht)

theorem intervalIntegrable_remCost (w s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    IntervalIntegrable (fun t => remCost w (t * s) + remCost w ((1 - t) * s))
      volume (0.12 : ℝ) 0.88 := by
  have hab : (0.12 : ℝ) ≤ 0.88 := by norm_num
  apply IntervalIntegrable.add
  · apply intervalIntegrable_remCost_comp (hs.le.trans hw) hab (by fun_prop)
    intro t ht
    exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 0.12).trans ht.1.le) hs.le
  · apply intervalIntegrable_remCost_comp (hs.le.trans hw) hab (by fun_prop)
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr (ht.2.trans (by norm_num))) hs.le

private theorem summable_inverseSquareTail (k : ℕ) :
    Summable (fun n : ℕ => 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2) := by
  simpa only [Nat.add_comm] using (summable_nat_add_iff (k + 1)).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))

private noncomputable def floorTail (v : ℝ) (k n : ℕ) : ℝ → ℝ :=
  (Iic (v / ((k + 1 + n : ℕ) : ℝ))).indicator id

private theorem integrable_floorTail (v : ℝ) (k n : ℕ) :
    IntegrableOn (floorTail v k n) (Ioc (0 : ℝ) 1) := by
  exact ((continuous_id.intervalIntegrable (0 : ℝ) 1).1).indicator measurableSet_Iic

private theorem integral_floorTail (v : ℝ) (hv : 1 ≤ v) (n : ℕ) :
    (∫ u in Ioc (0 : ℝ) 1, floorTail v ⌊v⌋₊ n u) =
      (v ^ 2 / 2) * (1 / ((⌊v⌋₊ + 1 + n : ℕ) : ℝ) ^ 2) := by
  let d : ℝ := ((⌊v⌋₊ + 1 + n : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hvd : v < d := by
    have hfloor := Nat.lt_floor_add_one v
    dsimp [d]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : v / d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (zero_le_one.trans hv) hd.le, (div_le_one hd).2 hvd.le⟩
  rw [← integral_of_le zero_le_one]
  change (∫ u in (0 : ℝ)..1, indicator {x | x ≤ v / d} id u) =
    (v ^ 2 / 2) * (1 / d ^ 2)
  rw [intervalIntegral.integral_indicator hc]
  simp only [id_eq, integral_id]
  field_simp [hd.ne']
  ring

private theorem tsum_floorTail (v : ℝ) (hv : 1 ≤ v) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∑' n : ℕ, floorTail v ⌊v⌋₊ n u) =
      u * (⌊v / u⌋₊ : ℝ) - (⌊v⌋₊ : ℝ) * u := by
  let k := ⌊v⌋₊
  let m := ⌊v / u⌋₊
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hkm : k ≤ m := Nat.le_floor (calc
    (k : ℝ) ≤ v := Nat.floor_le hv0
    _ ≤ v / u := (le_div_iff₀ hu.1).2 (mul_le_of_le_one_right hv0 hu.2))
  have hmem (n : ℕ) : u ∈ Iic (v / ((k + 1 + n : ℕ) : ℝ)) ↔ n < m - k := by
    have hpos : (0 : ℝ) < ((k + 1 + n : ℕ) : ℝ) := by positivity
    change u ≤ v / ((k + 1 + n : ℕ) : ℝ) ↔ _
    rw [le_div_iff₀ hpos, mul_comm, ← le_div_iff₀ hu.1,
      ← Nat.le_floor_iff' (by omega : k + 1 + n ≠ 0)]
    change k + 1 + n ≤ m ↔ _
    omega
  change (∑' n : ℕ, floorTail v k n u) = u * (m : ℝ) - (k : ℝ) * u
  calc
    (∑' n : ℕ, floorTail v k n u) = ∑ n ∈ Finset.range (m - k), floorTail v k n u := by
      apply tsum_eq_sum
      intro n hn
      exact indicator_of_notMem (fun hm => hn (Finset.mem_range.mpr ((hmem n).mp hm))) _
    _ = ∑ _n ∈ Finset.range (m - k), u := by
      apply Finset.sum_congr rfl
      intro n hn
      exact indicator_of_mem ((hmem n).mpr (Finset.mem_range.mp hn)) _
    _ = u * (m : ℝ) - (k : ℝ) * u := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hkm]
      ring

/-- The exact unit-interval residual integral, with the inverse-square tail starting
at the integer strictly above the width. -/
theorem remCost_unit_integral (v : ℝ) (hv : 1 ≤ v) :
    2 * (∫ u in (0 : ℝ)..1, remCost v u) =
      2 * v - (⌊v⌋₊ : ℝ) -
        v ^ 2 * (∑' n : ℕ, 1 / ((⌊v⌋₊ + 1 + n : ℕ) : ℝ) ^ 2) := by
  let k := ⌊v⌋₊
  have hnorm (n : ℕ) :
      (∫ u in Ioc (0 : ℝ) 1, ‖floorTail v k n u‖) =
        ∫ u in Ioc (0 : ℝ) 1, floorTail v k n u := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change ‖floorTail v k n u‖ = floorTail v k n u
    rw [Real.norm_of_nonneg]
    exact indicator_nonneg (fun _ _ => hu.1.le) u
  have hsum : Summable (fun n : ℕ => ∫ u in Ioc (0 : ℝ) 1, ‖floorTail v k n u‖) := by
    convert (summable_inverseSquareTail k).mul_left (v ^ 2 / 2) using 1
    funext n
    exact (hnorm n).trans (integral_floorTail v hv n)
  have htail :
      (∫ u in (0 : ℝ)..1, u * (⌊v / u⌋₊ : ℝ) - (k : ℝ) * u) =
        (v ^ 2 / 2) * (∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2) := by
    rw [integral_of_le zero_le_one]
    calc
      _ = ∫ u in Ioc (0 : ℝ) 1, (∑' n : ℕ, floorTail v k n u) := by
        exact setIntegral_congr_fun measurableSet_Ioc (fun u hu => (tsum_floorTail v hv hu).symm)
      _ = ∑' n : ℕ, ∫ u in Ioc (0 : ℝ) 1, floorTail v k n u :=
        (integral_tsum_of_summable_integral_norm (fun n => integrable_floorTail v k n) hsum).symm
      _ = _ := by
        rw [← tsum_mul_left]
        exact tsum_congr (integral_floorTail v hv)
  have hrem : IntervalIntegrable (remCost v) volume 0 1 :=
    intervalIntegrable_remCost_comp (zero_le_one.trans hv) zero_le_one measurable_id
      (fun _ hu => hu.1.le)
  have hfloor : IntervalIntegrable (fun u => u * (⌊v / u⌋₊ : ℝ)) volume 0 1 := by
    convert (intervalIntegrable_const (c := v)).sub hrem using 1
    ext u
    simp [remCost]
  have hlinear : IntervalIntegrable (fun u : ℝ => (k : ℝ) * u) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [integral_sub hfloor hlinear, intervalIntegral.integral_const_mul, integral_id] at htail
  change 2 * (∫ u in (0 : ℝ)..1, v - u * (⌊v / u⌋₊ : ℝ)) =
    2 * v - (k : ℝ) - v ^ 2 * (∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2)
  rw [integral_sub intervalIntegrable_const hfloor, intervalIntegral.integral_const]
  norm_num at htail ⊢
  linarith only [htail]

private theorem reciprocal_difference_le_inverse_sq {d : ℝ} (hd : 3 ≤ d) :
    1 / (d - 0.45) - 1 / (d + 0.55) ≤ 1 / d ^ 2 := by
  have hl : 0 < d - 0.45 := by linarith
  have hr : 0 < d + 0.55 := by linarith
  have hs : 0 < d ^ 2 := sq_pos_of_pos (by linarith)
  calc
    _ = 1 / ((d - 0.45) * (d + 0.55)) := by
      field_simp [hl.ne', hr.ne']
      ring
    _ ≤ _ := one_div_le_one_div_of_le hs (by nlinarith)

private theorem inverseSquareTail_ge {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) + 0.55) ≤ ∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2 := by
  let q (n : ℕ) : ℝ := 1 / ((k : ℝ) + 0.55 + (n : ℝ))
  have hterm (n : ℕ) : q n - q (n + 1) ≤ 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2 := by
    have hd : (3 : ℝ) ≤ ((k + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k+1+n)
    convert reciprocal_difference_le_inverse_sq hd using 3 <;>
      simp only [Nat.cast_add, Nat.cast_one] <;> ring
  have htel (N : ℕ) :
      (∑ n ∈ Finset.range N, (q n - q (n + 1))) = q 0 - q N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hden : Tendsto (fun n : ℕ => (k : ℝ) + 0.55 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hlim : Tendsto (fun N => q 0 - q N) atTop (𝓝 (q 0)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have hle := le_of_tendsto_of_tendsto' hlim
    (summable_inverseSquareTail k).hasSum.tendsto_sum_nat fun N => by
      rw [← htel]
      exact Finset.sum_le_sum (fun n _ => hterm n)
  simpa only [q, Nat.cast_zero, add_zero] using hle

private theorem inverseSquareTail_ge' {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 0.56) ≤ ∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2 := by
  by_cases h : 2 ≤ k
  · apply le_trans _ (inverseSquareTail_ge h)
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  · have hk1 : k = 1 := by omega
    subst k
    have hstep : (∑' n : ℕ, 1 / ((1 + 1 + n : ℕ) : ℝ) ^ 2) =
        1 / 4 + ∑' n : ℕ, 1 / ((2 + 1 + n : ℕ) : ℝ) ^ 2 := by
      rw [(summable_inverseSquareTail 1).tsum_eq_zero_add]
      have heq (n : ℕ) :
          1 / ((1 + 1 + (n + 1) : ℕ) : ℝ) ^ 2 =
            1 / ((2 + 1 + n : ℕ) : ℝ) ^ 2 :=
        congrArg (fun m : ℕ => 1 / (m : ℝ) ^ 2) (by omega)
      exact congrArg₂ (· + ·) (by norm_num) (tsum_congr heq)
    rw [hstep]
    have h2 := inverseSquareTail_ge (k := 2) (by decide)
    norm_num at h2 ⊢
    linarith

theorem remCost_unit_integral_le (v : ℝ) (hv : 1 ≤ v) :
    2 * (∫ u in (0 : ℝ)..1, remCost v u) ≤ (0.56 : ℝ) := by
  let k := ⌊v⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa only [Nat.cast_one] using hv)
  let d : ℝ := (k : ℝ) + 0.56
  have hd : 0 < d := by dsimp [d]; positivity
  have htail := mul_le_mul_of_nonneg_left (inverseSquareTail_ge' hk) (sq_nonneg v)
  have hsq : 0 ≤ (v - d) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
  have hcomplete : 2 * v - (k : ℝ) - v ^ 2 * (1 / d) =
      0.56 - (v - d) ^ 2 / d := by
    field_simp [hd.ne']
    dsimp [d]
    ring
  rw [remCost_unit_integral v hv]
  change 2 * v - (k : ℝ) - v ^ 2 * (∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2) ≤ _
  change v ^ 2 * (1 / d) ≤ v ^ 2 * (∑' n : ℕ, 1 / ((k + 1 + n : ℕ) : ℝ) ^ 2) at htail
  linarith only [htail, hsq, hcomplete]

private theorem remCost_scale (w t s : ℝ) (hs : s ≠ 0) :
    remCost w (t * s) = s * remCost (w / s) t := by
  have hdiv : w / (t * s) = w / s / t := by rw [div_div, mul_comm s t]
  rw [remCost, remCost, hdiv, mul_sub, mul_div_cancel₀ w hs]
  ring

theorem mean_remCost (w s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    (∫ t in (0.12 : ℝ)..0.88, (remCost w (t * s) + remCost w ((1 - t) * s))) ≤
      (0.76 : ℝ) * (0.58 * s) := by
  let a : ℝ := 0.12
  let b : ℝ := 0.88
  change (∫ t in a..b, (remCost w (t * s) + remCost w ((1 - t) * s))) ≤ _
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have hab : a ≤ b := by norm_num [a, b]
  have hb1 : b ≤ 1 := by norm_num [b]
  have hw0 : 0 ≤ w := hs.le.trans hw
  let f (t : ℝ) : ℝ := remCost w (t * s)
  have hf₀ : IntervalIntegrable f volume 0 a :=
    intervalIntegrable_remCost_comp hw0 ha (by fun_prop) (fun _ ht => mul_nonneg ht.1.le hs.le)
  have hf₁ : IntervalIntegrable f volume a b :=
    intervalIntegrable_remCost_comp hw0 hab (by fun_prop)
      (fun _ ht => mul_nonneg (ha.trans ht.1.le) hs.le)
  have hg₁ : IntervalIntegrable (fun t => f (1 - t)) volume a b := by
    simpa only [show 1 - b = a by norm_num [a, b], show 1 - a = b by norm_num [a, b]]
      using hf₁.symm.comp_sub_left 1
  have hsym : (∫ t in a..b, f (1 - t)) = ∫ t in a..b, f t := by
    simpa only [show 1 - b = a by norm_num [a, b], show 1 - a = b by norm_num [a, b]]
      using integral_comp_sub_left (a := a) (b := b) f 1
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha fun _ ht => remCost_nonneg hw0 (mul_nonneg ht.1 hs.le)
  have hlarge : (∫ t in a..b, f t) ≤ ∫ t in (0 : ℝ)..b, f t := by
    linarith only [hnonneg, integral_add_adjacent_intervals hf₀ hf₁]
  let v := w / (b * s)
  have hv : 1 ≤ v := (le_div_iff₀ (mul_pos hb hs)).2
    (by rw [one_mul]; exact (mul_le_of_le_one_left hs.le hb1).trans hw)
  have hscale (u : ℝ) : f (u * b) = (b * s) * remCost v u := by
    dsimp [f, v]
    rw [mul_assoc, remCost_scale w u (b * s) (mul_pos hb hs).ne']
  have hsub := integral_comp_mul_right (a := 0) (b := 1) f hb.ne'
  simp only [zero_mul, one_mul, smul_eq_mul, hscale, intervalIntegral.integral_const_mul] at hsub
  have hnormalized : (∫ t in (0 : ℝ)..b, f t) =
      b * ((b * s) * (∫ u in (0 : ℝ)..1, remCost v u)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  change (∫ t in a..b, (f t + f (1 - t))) ≤ _
  rw [intervalIntegral.integral_add hf₁ hg₁, hsym]
  calc
    _ ≤ 2 * (∫ t in (0 : ℝ)..b, f t) := by linarith only [hlarge]
    _ = (b * (b * s)) * (2 * (∫ u in (0 : ℝ)..1, remCost v u)) := by rw [hnormalized]; ring
    _ ≤ (b * (b * s)) * 0.56 :=
      mul_le_mul_of_nonneg_left (remCost_unit_integral_le v hv)
        (mul_nonneg hb.le (mul_nonneg hb.le hs.le))
    _ ≤ 0.76 * (0.58 * s) := by dsimp [b]; linarith

private theorem intervalIntegrable_indicator_of_measurableSet {f : ℝ → ℝ}
    {S : Set ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (hS : MeasurableSet S) :
    IntervalIntegrable (S.indicator f) volume a b :=
  ⟨hf.1.indicator hS, hf.2.indicator hS⟩

private theorem intervalIntegrable_endReflection {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88) :
    IntervalIntegrable (fun t => f (1 - t)) volume (0.12 : ℝ) 0.88 := by
  convert hf.symm.comp_sub_left 1 using 1 <;> norm_num

private theorem integral_endPair {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88) :
    (∫ t in (0.12 : ℝ)..0.88, (f t + f (1 - t))) =
      2 * (∫ t in (0.12 : ℝ)..0.88, f t) := by
  rw [intervalIntegral.integral_add hf (intervalIntegrable_endReflection hf),
    integral_comp_sub_left f 1]
  norm_num
  ring

/-- The fraction of total height surviving a threshold at height ratio `r`. -/
noncomputable def endHeightRatio (r : ℝ) : ℝ :=
  if r ≤ 0.12 then 1 else if r ≤ 0.88 then (0.88 ^ 2 - r ^ 2) / 0.76 else 0

private theorem integral_Ici_indicator_inside {f : ℝ → ℝ} {a r b : ℝ}
    (har : a ≤ r) (hrb : r ≤ b) (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, (Ici r).indicator f t) = ∫ t in r..b, f t := by
  let g := (Ici r).indicator f
  have hg := intervalIntegrable_indicator_of_measurableSet hf (measurableSet_Ici (a := r))
  have hleft : (∫ t in a..r, g t) = 0 := by
    calc
      _ = ∫ _t in a..r, (0 : ℝ) := by
        apply integral_congr_Ioo_of_le har
        intro t ht
        exact indicator_of_notMem (not_le.mpr ht.2) f
      _ = _ := intervalIntegral.integral_zero
  have hright : (∫ t in r..b, g t) = ∫ t in r..b, f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hrb] at ht
    exact indicator_of_mem ht.1 f
  change (∫ t in a..b, g t) = _
  have hga : IntervalIntegrable g volume a r := hg.mono_set' (by
    rw [uIoc_of_le har, uIoc_of_le (har.trans hrb)]
    exact Ioc_subset_Ioc_right hrb)
  have hgb : IntervalIntegrable g volume r b := hg.mono_set' (by
    rw [uIoc_of_le hrb, uIoc_of_le (har.trans hrb)]
    exact Ioc_subset_Ioc_left har)
  rw [← integral_add_adjacent_intervals hga hgb, hleft, hright, zero_add]

/-- The unnormalised integral of the two heights that meet the threshold. -/
theorem mean_endHeight (x s : ℝ) (hs : 0 < s) :
    (∫ t in (0.12 : ℝ)..0.88,
      ((if x ≤ t * s then t * s else 0) +
        (if x ≤ (1 - t) * s then (1 - t) * s else 0))) =
      (0.76 : ℝ) * (s * endHeightRatio (x / s)) := by
  let r := x / s
  let f (t : ℝ) : ℝ := t * s
  let g := (Ici r).indicator f
  have hg_eq (t : ℝ) : (if x ≤ t * s then t * s else 0) = g t := by
    simp only [g, f, indicator_apply, mem_Ici, r, div_le_iff₀ hs]
  have hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_indicator_of_measurableSet hf measurableSet_Ici
  simp only [hg_eq, integral_endPair hg]
  change 2 * (∫ t in (0.12 : ℝ)..0.88, g t) = 0.76 * (s * endHeightRatio r)
  have hle : (0.12 : ℝ) ≤ 0.88 := by norm_num
  by_cases hlow : r ≤ 0.12
  · have hfull : (∫ t in (0.12 : ℝ)..0.88, g t) = ∫ t in (0.12 : ℝ)..0.88, f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hle] at ht
      exact indicator_of_mem (hlow.trans ht.1) _
    rw [hfull, endHeightRatio, ite_eq_left hlow]
    dsimp [f]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  · by_cases hhigh : r ≤ 0.88
    · rw [integral_Ici_indicator_inside (le_of_not_ge hlow) hhigh hf,
        endHeightRatio, ite_eq_right hlow, ite_eq_left hhigh]
      dsimp [f]
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    · have hzero : (∫ t in (0.12 : ℝ)..0.88, g t) = 0 := by
        calc
          _ = ∫ _t in (0.12 : ℝ)..0.88, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hle] at ht
            exact indicator_of_notMem (fun hm => hhigh (hm.trans ht.2)) _
          _ = _ := intervalIntegral.integral_zero
      simp [hzero, endHeightRatio, hlow, hhigh]

/-- The unnormalised window cost for the two heights, bounded by the window length
after rescaling by the height. -/
theorem mean_endWindow_le (x z w s L : ℝ) (hs : 0 < s) (hw : 0 ≤ w)
    (hL : 0 < L) (hxz : x ≤ z) :
    (∫ t in (0.12 : ℝ)..0.88,
      ((if x < t * s ∧ t * s ≤ z then w / L else 0) +
        (if x < (1 - t) * s ∧ (1 - t) * s ≤ z then w / L else 0))) ≤
      2 * (z - x) * w / (s * L) := by
  let S := Ioc (x / s) (z / s)
  let f := S.indicator (fun _ : ℝ => w / L)
  have hf_eq (t : ℝ) : (if x < t * s ∧ t * s ≤ z then w / L else 0) = f t := by
    simp only [f, S, indicator_apply, mem_Ioc, div_lt_iff₀ hs, le_div_iff₀ hs]
  have hS : MeasurableSet S := measurableSet_Ioc
  have hf : IntervalIntegrable f volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_indicator_of_measurableSet intervalIntegrable_const hS
  simp only [hf_eq, integral_endPair hf]
  have hle : (0.12 : ℝ) ≤ 0.88 := by norm_num
  have hInt : (∫ t in (0.12 : ℝ)..0.88, f t) ≤ ((z - x) / s) * (w / L) := by
    rw [integral_of_le hle]
    dsimp [f]
    rw [MeasureTheory.integral_indicator hS, Measure.restrict_restrict hS,
      MeasureTheory.setIntegral_const, smul_eq_mul]
    have hμ : volume (S ∩ Ioc (0.12 : ℝ) 0.88) ≤ volume S := measure_mono inter_subset_left
    have hvol : volume S = ENNReal.ofReal ((z - x) / s) := by
      simp only [S, Real.volume_Ioc, sub_div]
    have hfin : volume S ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
    have hμreal := ENNReal.toReal_mono hfin hμ
    rw [hvol, ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hxz) hs.le)] at hμreal
    exact mul_le_mul_of_nonneg_right hμreal (div_nonneg hw hL.le)
  calc
    _ ≤ 2 * (((z - x) / s) * (w / L)) := mul_le_mul_of_nonneg_left hInt (by norm_num)
    _ = _ := by field_simp [hs.ne', hL.ne']

/-- The surviving residual cost is bounded by both the unrestricted residual
and the surviving row heights. -/
theorem mean_truncated_remCost_le (w x s : ℝ) (hs : 0 < s) (hw : s ≤ w) :
    (∫ t in (0.12 : ℝ)..0.88,
      ((if x ≤ t * s then remCost w (t * s) else 0) +
        (if x ≤ (1 - t) * s then remCost w ((1 - t) * s) else 0))) ≤
      (0.76 : ℝ) * (s * min 0.58 (endHeightRatio (x / s))) := by
  let r := x / s
  have hw0 : 0 ≤ w := hs.le.trans hw
  have hab : (0.12 : ℝ) ≤ 0.88 := by norm_num
  have hpos (t : ℝ) (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
      0 < t * s ∧ 0 < (1 - t) * s := by
    constructor <;> apply mul_pos _ hs <;> linarith [ht.1, ht.2]
  have hf : IntervalIntegrable (fun t => remCost w (t * s)) volume (0.12 : ℝ) 0.88 :=
    intervalIntegrable_remCost_comp hw0 hab (by fun_prop)
      (fun t ht => (hpos t (Ioc_subset_Icc_self ht)).1.le)
  have hg_eq (t : ℝ) :
      (if x ≤ t * s then remCost w (t * s) else 0) =
        (Ici r).indicator (fun u => remCost w (u * s)) t := by
    simp only [indicator_apply, mem_Ici, r, div_le_iff₀ hs]
  have hg := intervalIntegrable_indicator_of_measurableSet hf (measurableSet_Ici (a := r))
  have htrunc : IntervalIntegrable
      (fun t => (if x ≤ t * s then remCost w (t * s) else 0) +
        (if x ≤ (1 - t) * s then remCost w ((1 - t) * s) else 0))
      volume (0.12 : ℝ) 0.88 := by
    simp only [hg_eq]
    exact hg.add (intervalIntegrable_endReflection hg)
  have hh_eq (t : ℝ) :
      (if x ≤ t * s then t * s else 0) = (Ici r).indicator (fun u => u * s) t := by
    simp only [indicator_apply, mem_Ici, r, div_le_iff₀ hs]
  have hheight : IntervalIntegrable
      (fun t => (if x ≤ t * s then t * s else 0) +
        (if x ≤ (1 - t) * s then (1 - t) * s else 0))
      volume (0.12 : ℝ) 0.88 := by
    have hi : IntervalIntegrable (fun u : ℝ => u * s) volume (0.12 : ℝ) 0.88 :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have hhi := intervalIntegrable_indicator_of_measurableSet hi (measurableSet_Ici (a := r))
    simp only [hh_eq]
    exact hhi.add (intervalIntegrable_endReflection hhi)
  rw [mul_min_of_nonneg _ _ hs.le, mul_min_of_nonneg _ _ (by norm_num)]
  apply le_min
  · have hbound (h : ℝ) (hh : 0 < h) :
        (if x ≤ h then remCost w h else 0) ≤ remCost w h := by
      split
      · exact le_rfl
      · exact remCost_nonneg hw0 hh.le
    have hm := integral_mono_on hab htrunc (intervalIntegrable_remCost w s hs hw)
      (fun t ht => add_le_add (hbound _ (hpos t ht).1) (hbound _ (hpos t ht).2))
    apply hm.trans
    simpa only [mul_comm s (0.58 : ℝ)] using mean_remCost w s hs hw
  · have hbound (h : ℝ) (hh : 0 < h) :
        (if x ≤ h then remCost w h else 0) ≤ (if x ≤ h then h else 0) := by
      by_cases hx : x ≤ h
      · simpa [hx] using remCost_le_height hw0 hh
      · simp [hx]
    rw [← mean_endHeight x s hs]
    exact integral_mono_on hab htrunc hheight
      (fun t ht => add_le_add (hbound _ (hpos t ht).1) (hbound _ (hpos t ht).2))

end HR
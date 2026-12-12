import HR.EndAverageBatchCoordinates
import HR.EndAverageQuad
import HR.RoundingApplications

open MeasureTheory intervalIntegral Set
open Finset
open scoped BigOperators

noncomputable section
namespace HR

private theorem endBatch_exists_cutoff {I : Type} [Fintype I] (i : ℕ) (r : I → Box)
    (hr : ∀ a, EndBatchStrip i (r a)) :
    ∃ N : ℕ, max J (q i) < N ∧ ∀ a, b N < 0.12 * (r a).h := by
  classical
  have h (a : I) : ∃ n : ℕ, b (n + 1) < 0.12 * (r a).h :=
    has_bin_below _ (mul_pos (by norm_num) (hr a).pos)
  choose n hn using h
  let N := max (max J (q i) + 1) (Finset.univ.sup (fun a => n a + 1))
  refine ⟨N, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), ?_⟩
  intro a
  have hle : n a + 1 ≤ Finset.univ.sup (fun a => n a + 1) :=
    Finset.le_sup (f := fun a => n a + 1) (Finset.mem_univ a)
  exact (b_anti (Nat.succ_pos _) (hle.trans (le_max_right _ _))).trans_lt (hn a)

private def endBatchEdges (N : ℕ) : Finset ℝ := (Finset.Icc J N).image b

private theorem endBatch_cutoff_compare {N k : ℕ} {h : ℝ} (hN : 0 < N) (hh : b N < h) :
    (b (min k N) < h ↔ b k < h) ∧ (b (min k N) ≤ h ↔ b k ≤ h) ∧
      (h ≤ b (min k N) ↔ h ≤ b k) := by
  by_cases hk : k ≤ N
  · simp [min_eq_left hk]
  · have hnk := (le_of_not_ge hk : N ≤ k)
    have h' := (b_anti hN hnk).trans_lt hh
    simp [min_eq_right hnk, hh, hh.le, h', h'.le,
      not_le.mpr hh, not_le.mpr h']

private theorem endBatch_charge_cutoff {N l : ℕ} {r : Box} {t : ℝ}
    (hN : 0 < N) (hcut : b N < 0.12 * r.h) (hs : 0 < r.h)
    (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88) :
    endBatchPairCharge l r t =
      endCharge (b (min (l + 16) N)) (b (min l N)) (L l) r.w (t * r.h) +
        endCharge (b (min (l + 16) N)) (b (min l N)) (L l) r.w ((1 - t) * r.h) := by
  have hRow (h : ℝ) (hh : b N < h) :
      endCharge (x l) (z l) (L l) r.w h =
        endCharge (b (min (l + 16) N)) (b (min l N)) (L l) r.w h := by
    have hx := endBatch_cutoff_compare (k := l + 16) hN hh
    have hz := endBatch_cutoff_compare (k := l) hN hh
    by_cases hw : b (l + 16) < h ∧ h ≤ b l <;> by_cases hd : b (l + 16) ≤ h <;>
      simp [endCharge, x, z, hx.1, hx.2.1, hz.2.2, hw, hd]
  have h₁ := hcut.trans_le (mul_le_mul_of_nonneg_right ht.1 hs.le)
  have h₂ := hcut.trans_le (mul_le_mul_of_nonneg_right (endBatch_reflect_mem ht).1 hs.le)
  exact congrArg₂ (· + ·) (hRow _ h₁) (hRow _ h₂)

private theorem endBatch_quadrature_all_windows {N : ℕ} {r : Box}
    (hN : J ≤ N) (hs : 0 < r.h) (hcut : b N < 0.12 * r.h) {pts : Finset ℝ} {prob : ℝ → ℝ}
    (hpts : ∀ t ∈ pts, t ∈ Ioo (0.12 : ℝ) 0.88)
    (hquad : ∀ x₀ ∈ endBatchEdges N, ∀ z₀ ∈ endBatchEdges N, ∀ L₀ : ℝ,
      (∑ t ∈ pts, prob t *
        (endCharge x₀ z₀ L₀ r.w (t * r.h) + endCharge x₀ z₀ L₀ r.w ((1 - t) * r.h))) =
      (∫ t in (0.12 : ℝ)..0.88,
        (endCharge x₀ z₀ L₀ r.w (t * r.h) + endCharge x₀ z₀ L₀ r.w ((1 - t) * r.h))) / 0.76)
    (l : ℕ) (hl : J ≤ l) :
    (∑ t ∈ pts, prob t * endBatchPairCharge l r t) = endBatchMean l r := by
  have hEdge {k : ℕ} (hk : J ≤ k) : b (min k N) ∈ endBatchEdges N :=
    Finset.mem_image_of_mem b (Finset.mem_Icc.2 ⟨le_min hk hN, min_le_right _ _⟩)
  let f (t : ℝ) :=
    endCharge (b (min (l + 16) N)) (b (min l N)) (L l) r.w (t * r.h) +
      endCharge (b (min (l + 16) N)) (b (min l N)) (L l) r.w ((1 - t) * r.h)
  have hEq (t : ℝ) (ht : t ∈ Set.Icc (0.12 : ℝ) 0.88) :
      endBatchPairCharge l r t = f t :=
    endBatch_charge_cutoff (J_pos.trans_le hN) hcut hs ht
  have hInt : (∫ t in (0.12 : ℝ)..0.88, endBatchPairCharge l r t) =
      ∫ t in (0.12 : ℝ)..0.88, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0.12 : ℝ) ≤ 0.88)]
    exact hEq
  calc
    _ = ∑ t ∈ pts, prob t * f t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hEq t (Ioo_subset_Icc_self (hpts t ht))]
    _ = (∫ t in (0.12 : ℝ)..0.88, f t) / 0.76 :=
      hquad _ (hEdge (by omega)) _ (hEdge hl) _
    _ = _ := by rw [endBatchMean, hInt]

private theorem endBatch_strict_of_avoid {i N : ℕ} {r : Box} (hr : Row r)
    (hbin : bin r.h ∈ endBatchBins i N) (havoid : r.h ∉ endBatchEdges N) :
    r.h < b (bin r.h) := by
  have hb : b (bin r.h) ∈ endBatchEdges N :=
    Finset.mem_image_of_mem b (Finset.mem_Icc.mpr ⟨hr.index, (Finset.mem_Ico.mp hbin).2.le⟩)
  exact lt_of_le_of_ne hr.height.2 (fun heq => havoid (heq ▸ hb))

private theorem endBatch_sum_supported {P A : Finset ℝ} (hPA : P ⊆ A) (f : ℝ → ℝ) :
    (∑ t : A, if t.val ∈ P then f t.val else 0) = ∑ t ∈ P, f t := by
  rw [Finset.sum_coe_sort (s := A) (fun t : ℝ => if t ∈ P then f t else 0), ← Finset.sum_filter]
  have heq : A.filter (· ∈ P) = P := by
    ext t
    exact ⟨fun ht => (Finset.mem_filter.mp ht).2, fun ht => Finset.mem_filter.mpr ⟨hPA ht, ht⟩⟩
  rw [heq]

private theorem endBatch_round_linear {I G C : Type} [Fintype I] [Fintype G] [Fintype C]
    (p : I → G → ℝ) (v : I → G → C → ℝ) (a : I → G) (c : C → ℝ)
    (hc : ∀ k, 0 ≤ c k)
    (h : ∀ k, |(∑ j, v j (a j) k) - ∑ j, ∑ t, p j t * v j t k| ≤ 8) :
    (∑ j, ∑ k, c k * v j (a j) k) ≤
      (∑ j, ∑ t, p j t * (∑ k, c k * v j t k)) + ∑ k, 8 * c k := by
  let A (k : C) := ∑ j, v j (a j) k
  let B (k : C) := ∑ j, ∑ t, p j t * v j t k
  have hpoint (k : C) : c k * A k ≤ c k * B k + 8 * c k := by
    have hk : A k - B k ≤ 8 := (le_abs_self _).trans (h k)
    have hm := mul_le_mul_of_nonneg_left hk (hc k)
    rw [mul_sub] at hm
    linarith only [hm]
  have hs : (∑ k : C, c k * A k) ≤ ∑ k : C, (c k * B k + 8 * c k) :=
    Finset.sum_le_sum (fun k _ => hpoint k)
  rw [Finset.sum_add_distrib] at hs
  have hA : (∑ k, c k * A k) = ∑ j, ∑ k, c k * v j (a j) k := by
    simp only [A, Finset.mul_sum]
    exact Finset.sum_comm
  have hB : (∑ k, c k * B k) = ∑ j, ∑ t, p j t * (∑ k, c k * v j t k) := by
    calc
      _ = ∑ k, ∑ j, ∑ t, c k * (p j t * v j t k) := by simp only [B, Finset.mul_sum]
      _ = ∑ j, ∑ k, ∑ t, c k * (p j t * v j t k) := Finset.sum_comm
      _ = ∑ j, ∑ t, ∑ k, c k * (p j t * v j t k) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum, mul_left_comm]
  rwa [hA, hB] at hs

/-- All strips participate in one rounding instance. Its chosen cuts satisfy
every window, including windows below the finite bin support. -/
theorem endBatch_round_strips {I : Type} [Fintype I] (i : ℕ)
    (r : I → Box) (hr : ∀ a, EndBatchStrip i (r a))
    (hWidth : ∀ l : ℕ, J ≤ l →
      (8 * 16 * 20 * min (qTop i) (b l / 0.12)) / L l ≤ widthErr i)
    (hHeight : ∀ F : Finset ℕ, (∀ j ∈ F, q i ≤ j) →
      (∑ j ∈ F, 8 * (2.55 + 1.90) * b j) ≤ heightErr i) :
    ∃ cut : I → ℝ, (∀ a, cut a ∈ Ioo (0.12 : ℝ) 0.88) ∧
      ∀ l : ℕ, J ≤ l →
        (∑ a, endBatchPairCharge l (r a) (cut a)) ≤ (∑ a, endBatchMean l (r a)) + splitErr i := by
  classical
  obtain ⟨N, hN, hcut⟩ := endBatch_exists_cutoff i r hr
  have hNJ : J ≤ N := (le_max_left J (q i)).trans hN.le
  have hquad (a : I) := exists_endAverage_quadrature (endBatchEdges N) (r a).w (r a).h
    (hr a).pos (hr a).short_le (hr a).width_le
  choose pts prob hpSum hpPts hpQuad using hquad
  let A : Finset ℝ := Finset.univ.biUnion pts
  have hsub (a : I) : pts a ⊆ A := fun t ht =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ht⟩
  let p (a : I) (t : A) := if t.val ∈ pts a then prob a t.val else 0
  let V (a : I) (t : A) (c : EndBatchCoord i N) :=
    if t.val ∈ pts a then
      endBatchVec (endBatchLeft (r a) t.val) c + endBatchVec (endBatchRight (r a) t.val) c
    else 0
  have hinfo (a : I) {t : ℝ} (ht : t ∈ pts a) :
      t ∈ Set.Icc (0.12 : ℝ) 0.88 ∧
      bin (endBatchLeft (r a) t).h ∈ endBatchBins i N ∧
      bin (endBatchRight (r a) t).h ∈ endBatchBins i N ∧
      (endBatchLeft (r a) t).h < b (bin (endBatchLeft (r a) t).h) ∧
      (endBatchRight (r a) t).h < b (bin (endBatchRight (r a) t).h) := by
    obtain ⟨_, htI, hleft, hright⟩ := hpPts a t ht
    have ht₁ := Ioo_subset_Icc_self htI
    have ht₂ := endBatch_reflect_mem ht₁
    have hj₁ := endBatch_bin_mem (hr a) ht₁ hN (hcut a)
    have hj₂ := endBatch_bin_mem (hr a) ht₂ hN (hcut a)
    exact ⟨ht₁, hj₁, hj₂,
      endBatch_strict_of_avoid (endBatch_left_row (hr a) ht₁).1 hj₁ hleft,
      endBatch_strict_of_avoid (endBatch_left_row (hr a) ht₂).1 hj₂ hright⟩
  have hp0 (a : I) (t : A) : 0 ≤ p a t := by
    by_cases ht : t.val ∈ pts a
    · simpa only [p, ht, ite_true] using (hpPts a _ ht).1.le
    · simp [p, ht]
  have hp1 (a : I) : (∑ t : A, p a t) = 1 :=
    (endBatch_sum_supported (hsub a) (prob a)).trans (hpSum a)
  have hV (a : I) (t : A) : (∑ c : EndBatchCoord i N, |V a t c|) ≤ 4 := by
    by_cases ht : t.val ∈ pts a
    · obtain ⟨hI, hj₁, hj₂, _, _⟩ := hinfo a ht
      simpa only [V, ht, ite_true] using endBatch_pair_vec_norm (hr a) hI hj₁ hj₂
    · simp [V, ht]
  obtain ⟨choice, hchoice, herr⟩ := round_cost_choice p V 4 (by norm_num) hp0 hp1 hV
  have hchosen (a : I) : (choice a).val ∈ pts a := by
    by_contra! h
    simpa [p, h] using hchoice a
  refine ⟨fun a => (choice a).val, fun a => (hpPts a _ (hchosen a)).2.1, ?_⟩
  intro l hl
  let c : EndBatchCoord i N → ℝ := endBatchCoeff l
  have hDot (a : I) (t : A) :
      (∑ k : EndBatchCoord i N, c k * V a t k) =
        if t.val ∈ pts a then endBatchPairCharge l (r a) t.val else 0 := by
    by_cases ht : t.val ∈ pts a
    · obtain ⟨hI, hj₁, hj₂, hs₁, hs₂⟩ := hinfo a ht
      simpa only [c, V, ht, ite_true] using endBatch_pair_dot hl (hr a) hI hj₁ hj₂ hs₁ hs₂
    · simp [V, ht]
  have hMean (a : I) :
      (∑ t : A, p a t * (∑ k, c k * V a t k)) = endBatchMean l (r a) := by
    calc
      _ = ∑ t : A, if t.val ∈ pts a then prob a t.val * endBatchPairCharge l (r a) t.val else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hDot]
        by_cases ht : t.val ∈ pts a <;> simp [p, ht]
      _ = ∑ t ∈ pts a, prob a t * endBatchPairCharge l (r a) t :=
        endBatch_sum_supported (hsub a) (fun t => prob a t * endBatchPairCharge l (r a) t)
      _ = _ := endBatch_quadrature_all_windows hNJ (hr a).pos (hcut a)
        (fun t ht => (hpPts a t ht).2.1) (hpQuad a) l hl
  have hround := endBatch_round_linear p V choice c (endBatch_coeff_nonneg l)
    (fun k => (herr k).trans_eq (by norm_num))
  simp only [hMean] at hround
  simp only [hDot, hchosen, ite_true] at hround
  exact hround.trans (add_le_add le_rfl (endBatch_coeff_sum_le hl hWidth hHeight))

end HR
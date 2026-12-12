import HR.Offers
import HR.SpectrumLocal
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

noncomputable section

namespace HR

open Finset
open scoped BigOperators
open Classical

theorem window_cost_eq (l : ℕ) (hl : J ≤ l) (r : Box) (hr : Row r) :
    (∑ m ∈ window l, if bin r.h = m then r.w else 0) =
      (if outputWindow l r.h then r.w else 0) := by
  rw [outputWindow_iff_bin_mem hl hr.1 hr.2.2]
  simp [Finset.sum_ite_eq]

private theorem label_tbin {n k : ℕ} (hk : J ≤ k) (hn : n ∈ labels k) :
    tbin n = k := ((mem_labels_iff hk).1 hn).2.index

private theorem labels_pairwise_disjoint {K : Finset ℕ} (hk : ∀ k ∈ K, J ≤ k) :
    Set.PairwiseDisjoint (K : Set ℕ) labels := by
  intro k hkm t htm hne
  apply Finset.disjoint_left.2
  intro n hn hnt
  exact hne ((label_tbin (hk k hkm) hn).symm.trans (label_tbin (hk t htm) hnt))

private theorem mem_slotSet_on_label {r : Box} {n k : ℕ}
    (hr : Row r) (hk : J ≤ k) (hn : n ∈ labels k) :
    n ∈ slotSet r ↔ eligible (bin r.h) k := by
  constructor
  · intro h
    obtain ⟨t, ht, he, hnt⟩ := (mem_choices_iff hr.index).1 h
    have htk := (label_tbin ht hnt).symm.trans (label_tbin hk hn)
    simpa only [htk] using he
  · intro h
    exact (mem_choices_iff hr.index).2 ⟨k, hk, h, hn⟩

private theorem slotSet_subset_labels {r : Box} {K : Finset ℕ} (hr : Row r)
    (hcover : ∀ k, eligible (bin r.h) k → k ∈ K) :
    slotSet r ⊆ K.biUnion labels := by
  intro n hn
  obtain ⟨k, _, he, hnk⟩ := (mem_choices_iff hr.index).1 hn
  exact Finset.mem_biUnion.2 ⟨k, hcover k he, hnk⟩

-- Each occurrence of a slot retains its own reciprocal choice count.
private def slotRate (r : Box) (k : ℕ) : ℝ :=
  if eligible (bin r.h) k then 1 / ((slotSet r).card : ℝ) else 0

private def binPressure (A : Multiset Box) (k : ℕ) : ℝ :=
  (A.map fun r => slotRate r k).sum

private theorem slotRate_nonneg (r : Box) (k : ℕ) : 0 ≤ slotRate r k := by
  unfold slotRate
  split_ifs <;> positivity

private theorem pressure_on_label (A : Multiset Box) (hA : ∀ r ∈ A, Row r) {k n : ℕ}
    (hk : J ≤ k) (hn : n ∈ labels k) : pressure A n = binPressure A k := by
  unfold pressure binPressure
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro r hr
  simp only [slotRate, mem_slotSet_on_label (hA r hr) hk hn]

private theorem binPressure_le (A : Multiset Box) (hA : ∀ r ∈ A, Row r)
    (hp : ∀ n : ℕ, pressure A n ≤ 1) {k : ℕ} (hk : J ≤ k) : binPressure A k ≤ 1 := by
  have hpos : 0 < (labels k).card := (by decide : 0 < 570000).trans_le (labels_card_lower hk)
  obtain ⟨n, hn⟩ := Finset.card_pos.1 hpos
  rw [← pressure_on_label A hA hk hn]
  exact hp n

private theorem slotRate_sum (K : Finset ℕ) (r : Box)
    (hcover : ∀ k, eligible (bin r.h) k → k ∈ K) :
    ∑ k ∈ K, slotRate r k = 16 * (1 / ((slotSet r).card : ℝ)) := by
  let j := bin r.h
  have hfilter : K.filter (eligible j) = Ico (j + 4) (j + 20) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h.1, by have := h.2; omega⟩
    · intro h
      have he : eligible j k := ⟨h.1, by have := h.2; omega⟩
      exact ⟨hcover k he, he⟩
  have hcard : (Ico (j + 4) (j + 20)).card = 16 := by rw [Nat.card_Ico]; omega
  unfold slotRate
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, hcard]
  norm_num [nsmul_eq_mul]

private theorem gap_cost_window_eq (l : ℕ) (hl : J ≤ l) (H : ℝ) (n : ℕ)
    (hr : Row (above H n)) (dec : Decidable (outputWindow l (above H n).h)) :
    (∑ m ∈ window l, gapCost H n m) =
      @ite ℝ (outputWindow l (above H n).h) dec (tile n).w 0 := by
  have h := window_cost_eq l hl (above H n) hr
  by_cases hout : outputWindow l (above H n).h
  · rw [ite_eq_left hout] at h ⊢
    exact h
  · rw [ite_eq_right hout] at h ⊢
    exact h

private theorem row_of_eligible_output {j k n : ℕ} {H : ℝ} (hj : J₀ ≤ j)
    (hk : J ≤ k) (hH : InBin j H) (he : eligible j k) (hn : n ∈ labels k) :
    Row (above H n) := by
  have h := eligible_tile_bounds hj hk hH he hn
  exact ⟨h.gap_pos, h.gap_lt_width.le, h.gap_le_T.trans (by linarith [T_pos])⟩

private theorem row_gap_sum_eq (l : ℕ) (hl : J ≤ l) (r : Box) (hr : Row r) :
    (∑ n ∈ slotSet r, ∑ m ∈ window l, gapCost r.h n m) =
      rowOutputCost l (bin r.h) r.h := by
  unfold rowOutputCost rowOutputLabels
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨k, hk, he, hnk⟩ := (mem_choices_iff hr.index).1 hn
  have hrow := row_of_eligible_output ((by decide : J₀ ≤ J).trans hr.index) hk hr.height he hnk
  exact gap_cost_window_eq l hl r.h n hrow _

private theorem default_output_row {k n d : ℕ} (hk : J ≤ k) (hn : n ∈ labels k)
    (hd : d ∈ Ico 4 20) : Row (above (b (k - d)) n) := by
  have hk' : 45000 ≤ k := hk
  have hd' := Finset.mem_Ico.1 hd
  have hj : J₀ ≤ k - d := by change 44981 ≤ k - d; omega
  have he : eligible (k - d) k := ⟨by omega, by omega⟩
  have hH : InBin (k - d) (b (k - d)) :=
    ⟨b_strict (J₀_pos.trans_le hj) (Nat.lt_succ_self _), le_rfl⟩
  exact row_of_eligible_output hj hk hH he hn

private theorem default_gap_sum_eq (l : ℕ) (hl : J ≤ l) {k : ℕ} (hk : J ≤ k) :
    (∑ n ∈ labels k, ∑ m ∈ window l, Dcost n m) = mainOutputCost l k / 16 := by
  have hpoint (n : ℕ) (hn : n ∈ labels k) :
      (∑ m ∈ window l, Dcost n m) =
        (∑ d ∈ Ico 4 20, if outputWindow l (above (b (k - d)) n).h then (tile n).w else 0) / 16 := by
    unfold Dcost
    rw [← Finset.sum_div, Finset.sum_comm]
    apply congrArg (fun t : ℝ => t / 16)
    refine Finset.sum_nbij (fun d : Fin 16 => d.val + 4) ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_Ico.2 ⟨by omega, by have := d.isLt; omega⟩
    · intro a _ b _ hab
      exact Fin.ext (by dsimp at hab; omega)
    · intro d hd
      have hd' := Finset.mem_Ico.1 hd
      exact ⟨⟨d - 4, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro d _
      have hd : d.val + 4 ∈ Ico 4 20 := Finset.mem_Ico.2 ⟨by omega, by have := d.isLt; omega⟩
      have hrow := default_output_row hk hn hd
      rw [show mainHt n d = b (k - (d.val + 4)) by simp only [mainHt, label_tbin hk hn]]
      exact gap_cost_window_eq l hl _ n hrow _
  calc
    _ = ∑ n ∈ labels k,
        (∑ d ∈ Ico 4 20, if outputWindow l (above (b (k - d)) n).h then (tile n).w else 0) / 16 :=
      Finset.sum_congr rfl hpoint
    _ = _ := by
      rw [← Finset.sum_div]
      apply congrArg (fun t : ℝ => t / 16)
      symm
      unfold mainOutputCost mainOutputPairs
      rw [Finset.sum_filter]
      exact Finset.sum_product_right _ _ _

private theorem sum_multiset_comm {ι α : Type*} (S : Finset ι) (A : Multiset α)
    (f : α → ι → ℝ) :
    (∑ i ∈ S, (A.map fun a => f a i).sum) = (A.map fun a => ∑ i ∈ S, f a i).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp only [Finset.sum_insert hi, Multiset.sum_map_add, ih]

private theorem weighted_default_eq (N : Finset ℕ) (A : Multiset Box)
    (hs : ∀ r ∈ A, slotSet r ⊆ N) (g : ℕ → ℝ) :
    (A.map fun r => (∑ n ∈ slotSet r, g n) / ((slotSet r).card : ℝ)).sum =
      ∑ n ∈ N, pressure A n * g n := by
  have hR (r : Box) (hr : r ∈ A) : N.filter (fun n => n ∈ slotSet r) = slotSet r := by
    ext n
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hs r hr h))
  calc
    _ = (A.map fun r => ∑ n ∈ N, (if n ∈ slotSet r then 1 / ((slotSet r).card : ℝ) else 0) * g n).sum := by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro r hr
      rw [Finset.sum_div]
      have hsum :
          (∑ n ∈ slotSet r, g n / ((slotSet r).card : ℝ)) =
            ∑ n ∈ N.filter (fun n => n ∈ slotSet r), g n / ((slotSet r).card : ℝ) :=
        Finset.sum_congr (hR r hr).symm (fun _ _ => rfl)
      rw [hsum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    _ = ∑ n ∈ N, (A.map fun r => (if n ∈ slotSet r then 1 / ((slotSet r).card : ℝ) else 0) * g n).sum :=
      (sum_multiset_comm N A _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      exact Multiset.sum_map_mul_right

private theorem window_bill_split (l : ℕ) (N : Finset ℕ) (A : Multiset Box)
    (hs : ∀ r ∈ A, slotSet r ⊆ N) :
    (∑ m ∈ window l, (baseBill N m + slotBill A m)) =
      (∑ n ∈ N, (1 - pressure A n) * (∑ m ∈ window l, Dcost n m)) +
        (A.map fun r => (∑ n ∈ slotSet r, ∑ m ∈ window l, gapCost r.h n m) /
          ((slotSet r).card : ℝ)).sum := by
  have hsplit (m : ℕ) :
      baseBill N m + slotBill A m =
        (∑ n ∈ N, (1 - pressure A n) * Dcost n m) +
          (A.map fun r => (∑ n ∈ slotSet r, gapCost r.h n m) / ((slotSet r).card : ℝ)).sum := by
    unfold baseBill slotBill meanDelta
    simp only [Finset.sum_sub_distrib, sub_div, Multiset.sum_map_sub]
    rw [weighted_default_eq N A hs]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    ring
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · rw [sum_multiset_comm]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro r _
    rw [← Finset.sum_div, Finset.sum_comm]


-- Charge each row's window output equally to its sixteen eligible bins.
private theorem table_bins_eq (l : ℕ) (hl : J ≤ l) (K : Finset ℕ) (hk : ∀ k ∈ K, J ≤ k)
    (A : Multiset Box) (ha : ∀ r ∈ A, Row r ∧ ∀ k, eligible (bin r.h) k → k ∈ K) :
    (∑ m ∈ window l, (baseBill (K.biUnion labels) m + slotBill A m)) =
      ∑ k ∈ K, ((1 - binPressure A k) * (mainOutputCost l k / 16) +
        (A.map fun r => slotRate r k * (rowOutputCost l (bin r.h) r.h / 16)).sum) := by
  have hr (r : Box) (h : r ∈ A) : Row r := (ha r h).1
  rw [window_bill_split l _ A (fun r h => slotSet_subset_labels (hr r h) (ha r h).2)]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_biUnion (labels_pairwise_disjoint hk)]
    apply Finset.sum_congr rfl
    intro k hkK
    calc
      _ = ∑ n ∈ labels k, (1 - binPressure A k) * (∑ m ∈ window l, Dcost n m) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [pressure_on_label A hr (hk k hkK) hn]
      _ = _ := by rw [← Finset.mul_sum, default_gap_sum_eq l hl (hk k hkK)]
  · rw [sum_multiset_comm]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro r h
    rw [row_gap_sum_eq l hl r (hr r h), ← Finset.sum_mul, slotRate_sum K r (ha r h).2]
    ring

private theorem supported_cost_le (l k : ℕ) (cost : ℝ)
    (hc : cost ≤ spectrumCostBound l k) (hs : 0 < cost → Spectrum.InSpectrum l k) :
    cost / 16 ≤ if Spectrum.InSpectrum l k then Spectrum.fractionalCost l k else 0 := by
  by_cases h : Spectrum.InSpectrum l k
  · rw [ite_eq_left h]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  · rw [ite_eq_right h]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt (fun hp => h (hs hp))) (by norm_num)

/-- The full fractional table contribution to an output window. -/
theorem fractional_table (l : ℕ) (hl : J ≤ l) (K : Finset ℕ) (hk : ∀ k ∈ K, J ≤ k)
    (A : Multiset Box) (ha : ∀ r ∈ A, Row r ∧ ∀ k, eligible (bin r.h) k → k ∈ K)
    (hp : ∀ n : ℕ, pressure A n ≤ 1) :
    (∑ m ∈ window l, (baseBill (K.biUnion labels) m + slotBill A m)) ≤
      ∑ k ∈ K.filter (fun k => Spectrum.InSpectrum l k), Spectrum.fractionalCost l k := by
  rw [table_bins_eq l hl K hk A ha, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k hkK
  let C : ℝ := if Spectrum.InSpectrum l k then Spectrum.fractionalCost l k else 0
  have hk' := hk k hkK
  have hRemain : 0 ≤ 1 - binPressure A k :=
    sub_nonneg.mpr (binPressure_le A (fun r hr => (ha r hr).1) hp hk')
  have hMain : mainOutputCost l k / 16 ≤ C :=
    supported_cost_le l k _ (main_output_cost_le hl hk') (main_output_spectrum_of_pos hk')
  have hSlot (r : Box) (hr : r ∈ A) :
      slotRate r k * (rowOutputCost l (bin r.h) r.h / 16) ≤ slotRate r k * C := by
    by_cases he : eligible (bin r.h) k
    · have hRow := (ha r hr).1
      have hCost : rowOutputCost l (bin r.h) r.h / 16 ≤ C :=
        supported_cost_le l k _ (row_output_cost_le hl hRow.index hk' hRow.height he)
          (row_output_spectrum_of_pos hRow.index hRow.height he)
      exact mul_le_mul_of_nonneg_left hCost (slotRate_nonneg r k)
    · simp only [slotRate, ite_eq_right he, zero_mul, le_refl]
  calc
    _ ≤ (1 - binPressure A k) * C + (A.map fun r => slotRate r k * C).sum :=
      add_le_add (mul_le_mul_of_nonneg_left hMain hRemain)
        (Multiset.sum_map_le_sum_map _ _ hSlot)
    _ = C := by
      rw [Multiset.sum_map_mul_right]
      change (1 - binPressure A k) * C + binPressure A k * C = C
      ring

end HR


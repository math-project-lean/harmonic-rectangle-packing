import HR.Account
import HR.SpectrumTable

noncomputable section

open Finset
open scoped BigOperators

namespace HR

private theorem tail_label {n : ℕ} (hn : M ≤ n) : J ≤ tbin n ∧ n ∈ labels (tbin n) := by
  have hy : 0 < (tile n).h := by unfold tile; positivity
  have hnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM : 0 < (M : ℝ) := by exact_mod_cast M_pos
  have hT : (tile n).h ≤ T := by
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ T
    rw [show T = 1 / (M : ℝ) by rw [castM]; rfl]
    exact div_le_div_of_nonneg_left (by norm_num) hM (by linarith only [hnR])
  have hk : J ≤ tbin n := le_bin hy (by simpa only [b_J] using hT)
  exact ⟨hk, (mem_labels_iff hk).2 ⟨hn, bin_spec hy hT⟩⟩

private theorem account_full_labels (i : ℕ) :
    (Ico J (q (i + 1))).biUnion labels = decided i ∪ tilePhase i := by
  rw [← decided_succ]
  ext n
  simp only [mem_biUnion, mem_Ico, mem_decided]
  constructor
  · rintro ⟨k, ⟨hk, hp⟩, hn⟩
    have h := (mem_labels_iff hk).1 hn
    have ht : tbin n = k := h.2.index
    exact ⟨h.1, ht ▸ Nat.lt_succ_of_le (phaseRank_le_iff.2 hp)⟩
  · rintro ⟨hn, hi⟩
    have ⟨hk, hn'⟩ := tail_label hn
    exact ⟨tbin n, ⟨hk, phaseRank_le_iff.1 (Nat.le_of_lt_succ hi)⟩, hn'⟩

private theorem account_full_base (i m : ℕ) :
    baseBill ((Ico J (q (i + 1))).biUnion labels) m =
      baseBill (decided i) m + baseBill (tilePhase i) m := by
  unfold baseBill
  rw [account_full_labels, Finset.sum_union (decided_disjoint i)]

private theorem gapCost_nonneg_account (h : ℝ) (n m : ℕ) : 0 ≤ gapCost h n m := by
  unfold gapCost tile
  split <;> positivity

private theorem baseBill_nonneg_account (g : Finset ℕ) (m : ℕ) : 0 ≤ baseBill g m := by
  unfold baseBill Dcost
  exact Finset.sum_nonneg fun n _ =>
    div_nonneg (Finset.sum_nonneg fun d _ => gapCost_nonneg_account (mainHt n d) n m) (by norm_num)

private theorem pool_count_le_card {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {g : Pool}
    (hg : g ∈ pools i) : ((U.map Prod.snd).count g : ℝ) ≤ (g.card : ℝ) := by
  have hsize := (pools_size hg).1
  obtain ⟨n, hn⟩ := Finset.card_pos.1 ((by decide : 0 < 1024).trans_le hsize)
  have hc := c.count g hg n hn
  have hp := mul_le_mul_of_nonneg_right (c.capacity n) (Nat.cast_nonneg g.card : (0 : ℝ) ≤ g.card)
  have hgR : (1024 : ℝ) ≤ g.card := by exact_mod_cast hsize
  linarith only [hc, hp, hgR]

private theorem outstanding_default_le {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (m : ℕ) :
    (U.map fun a => baseBill a.2 m / (a.2.card : ℝ)).sum ≤ baseBill (tilePhase i) m := by
  let Q := U.map Prod.snd
  let f (g : Pool) : ℝ := baseBill g m / (g.card : ℝ)
  have hsub : Q.toFinset ⊆ pools i := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hg)
    exact (c.waiting a ha).2.1
  calc
    _ = (Q.map f).sum := by simp only [Q, Multiset.map_map, Function.comp_apply, f]
    _ = ∑ g ∈ Q.toFinset, (Q.count g : ℝ) * f g := by
      simpa only [nsmul_eq_mul] using Finset.sum_multiset_map_count Q f
    _ = ∑ g ∈ pools i, (Q.count g : ℝ) * f g := by
      apply Finset.sum_subset hsub
      intro g _ h
      have hz : Q.count g = 0 := Multiset.count_eq_zero_of_notMem fun hg => h (Multiset.mem_toFinset.2 hg)
      rw [hz, Nat.cast_zero, zero_mul]
    _ ≤ ∑ g ∈ pools i, baseBill g m := by
      apply Finset.sum_le_sum
      intro g hg
      have hsize := (pools_size hg).1
      have hgc : 0 < (g.card : ℝ) := by exact_mod_cast (show 0 < g.card from (by decide : 0 < 1024).trans_le hsize)
      calc
        _ ≤ (g.card : ℝ) * f g :=
          mul_le_mul_of_nonneg_right (pool_count_le_card c hg)
            (div_nonneg (baseBill_nonneg_account g m) hgc.le)
        _ = _ := by dsimp [f]; field_simp [hgc.ne']
    _ = _ := by
      unfold baseBill
      rw [← pools_cover i, Finset.sum_biUnion (pools_disjoint i)]
      rfl

-- The unfilled portion of each current pool retains nonnegative default cost.
private theorem outstanding_bill_nonneg {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (m : ℕ) :
    0 ≤ groupBill U m + baseBill (tilePhase i) m := by
  have hP (a : Offer) : -(baseBill a.2 m / (a.2.card : ℝ)) ≤ meanDelta a m := by
    unfold meanDelta baseBill
    rw [Finset.sum_sub_distrib, sub_div]
    have hp : 0 ≤ (∑ n ∈ a.2, gapCost a.1.h n m) / (a.2.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun n _ => gapCost_nonneg_account a.1.h n m)
        (Nat.cast_nonneg _)
    linarith only [hp]
  have hGroup := Multiset.sum_map_le_sum_map (s := U)
    (fun a => -(baseBill a.2 m / (a.2.card : ℝ))) (fun a => meanDelta a m) (fun a _ => hP a)
  rw [Multiset.sum_map_neg] at hGroup
  unfold groupBill
  linarith only [hGroup, outstanding_default_le c m]


private theorem row_of_account_gap {j k n : ℕ} {h : ℝ} (hj : J₀ ≤ j) (hk : J ≤ k)
    (hbin : InBin j h) (he : eligible j k) (hn : n ∈ labels k) : Row (above h n) := by
  have hgeo := eligible_tile_bounds hj hk hbin he hn
  exact ⟨hgeo.gap_pos, hgeo.gap_lt_width.le, hgeo.gap_le_T.trans (by linarith only [T_pos])⟩

private theorem account_hit_row {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {h : Hit} (hh : h ∈ H) :
    Row (hitsGap h) := by
  have hr := (c.rows h.1 (c.hit_slot hh)).1
  obtain ⟨hk, hn⟩ := tail_label ((mem_decided.1 (c.hit_label hh)).1)
  obtain ⟨k, hk', he, hn'⟩ := (mem_choices_iff hr.index).1 (c.valid h hh)
  have ht : tbin h.2 = k := ((mem_labels_iff hk').1 hn').2.index
  have he' : eligible (bin h.1.h) (tbin h.2) := by rwa [ht]
  exact row_of_account_gap ((by decide : J₀ ≤ J).trans hr.index) hk hr.height he' hn

private theorem account_spare_row {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {a : Spare} (ha : a ∈ S) :
    Row (spareGap a) := by
  obtain ⟨hk, hn⟩ := tail_label ((mem_decided.1 (c.spare_label ha)).1)
  have hkr : 45000 ≤ tbin a.1 := hk
  have hd := a.2.isLt
  let j := tbin a.1 - (a.2.val + 4)
  have hj : J₀ ≤ j := by
    change 44981 ≤ tbin a.1 - (a.2.val + 4)
    omega
  have he : eligible j (tbin a.1) := by
    unfold eligible j
    exact ⟨by omega, by omega⟩
  have hbin : InBin j (mainHt a.1 a.2) := by
    change InBin j (b j)
    exact ⟨b_strict (J₀_pos.trans_le hj) (Nat.lt_succ_self _), le_rfl⟩
  exact row_of_account_gap hj hk hbin he hn

private theorem weight_mul_L_le_sum (l : ℕ) (r : Box) (hr : Row r) :
    weight l r * L l ≤ ∑ m ∈ window l, if bin r.h = m then r.w else 0 := by
  by_cases hm : bin r.h ∈ window l
  · have hi : bin r.h ≤ l + 15 := by
      have h := (Finset.mem_Ico.1 hm).2
      omega
    have hiR : (bin r.h : ℝ) ≤ (l : ℝ) + 15 := by exact_mod_cast hi
    have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
    rw [weight, ite_eq_left hm, Finset.sum_ite_eq, ite_eq_left hm]
    unfold L
    calc
      _ = (bin r.h : ℝ) * r.w / ((l : ℝ) + 15) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by
        simpa only [mul_comm r.w ((l : ℝ) + 15)] using mul_le_mul_of_nonneg_right hiR hw)
  · simp [weight, Finset.sum_ite_eq, hm]

private theorem load_mul_L_le_bills {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (l : ℕ) :
    load l (H.map hitsGap + S.map spareGap) * L l ≤
      ∑ m ∈ window l, (hitBill H m + spareBill S m) := by
  rw [load_add, add_mul, Finset.sum_add_distrib]
  apply add_le_add
  · simp only [load, hitBill, Multiset.map_map, Function.comp_apply]
    rw [← Multiset.sum_map_mul_right, ← Multiset.sum_map_sum]
    exact Multiset.sum_map_le_sum_map _ _ fun h hh =>
      weight_mul_L_le_sum l (hitsGap h) (account_hit_row c hh)
  · simp only [load, spareBill, Multiset.map_map, Function.comp_apply]
    rw [← Multiset.sum_map_mul_right, ← Multiset.sum_map_sum]
    exact Multiset.sum_map_le_sum_map _ _ fun a ha =>
      weight_mul_L_le_sum l (spareGap a) (account_spare_row c ha)

/-- The general rows generated by the accounted assignments have window load at most 0.84. -/
theorem Account.gap_load {i : ℕ} {A : Multiset Box} {U : Multiset Offer} {H : Multiset Hit}
    {S : Multiset Spare} (c : Account i A U H S) (l : ℕ) (hl : J ≤ l) :
    load l (H.map hitsGap + S.map spareGap) ≤ 0.84 := by
  classical
  let K := Ico J (q (i + 1))
  have hk (k : ℕ) (hm : k ∈ K) : J ≤ k := (Finset.mem_Ico.1 hm).1
  have hSlots (r : Box) (hr : r ∈ A) : Row r ∧ ∀ k, eligible (bin r.h) k → k ∈ K := by
    obtain ⟨hrow, hi⟩ := c.rows r hr
    refine ⟨hrow, fun k he => Finset.mem_Ico.2 ⟨hrow.index.trans (by have := he.1; omega), ?_⟩⟩
    exact phaseRank_le_iff.1 ((eligible_phaseRank he).2.trans (Nat.succ_le_of_lt hi))
  have hTable := fractional_table l hl K hk A hSlots (fun n => (c.capacity n).trans (by norm_num))
  have hUpper := assignment_total i l hl (K.filter (fun k => Spectrum.InSpectrum l k)) (by
    intro k h
    obtain ⟨hkK, hs⟩ := Finset.mem_filter.1 h
    exact ⟨hk k hkK, hs⟩)
  have hPoint (m : ℕ) : hitBill H m + spareBill S m ≤
      (baseBill (K.biUnion labels) m + slotBill A m) +
        (hitBill H m + spareBill S m + groupBill U m - baseBill (decided i) m - slotBill A m) := by
    have hBase : baseBill (K.biUnion labels) m =
        baseBill (decided i) m + baseBill (tilePhase i) m := account_full_base i m
    linarith only [hBase, outstanding_bill_nonneg c m]
  have hBill : (∑ m ∈ window l, (hitBill H m + spareBill S m)) < 0.84 * L l := by
    calc
      _ ≤ ∑ m ∈ window l, ((baseBill (K.biUnion labels) m + slotBill A m) +
            (hitBill H m + spareBill S m + groupBill U m - baseBill (decided i) m - slotBill A m)) :=
        Finset.sum_le_sum (fun m _ => hPoint m)
      _ = (∑ m ∈ window l, (baseBill (K.biUnion labels) m + slotBill A m)) +
            (∑ m ∈ window l, (hitBill H m + spareBill S m + groupBill U m -
              baseBill (decided i) m - slotBill A m)) := Finset.sum_add_distrib
      _ ≤ (∑ k ∈ K.filter (fun k => Spectrum.InSpectrum l k), Spectrum.fractionalCost l k) +
            (∑ j ∈ range i, assignmentErr j l) := add_le_add hTable (c.error l hl)
      _ < _ := hUpper
  exact (mul_le_mul_iff_left₀ (L_pos l)).1 ((load_mul_L_le_bills c l).trans hBill.le)

end HR


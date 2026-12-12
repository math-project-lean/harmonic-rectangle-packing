import HR.Funding
import HR.SpectrumAccount
import HR.FirstPressure
import Mathlib.Data.Multiset.AddSub

noncomputable section

namespace HR

private theorem row_of_gap_bounds {j n : ℕ} {h : ℝ} (hgeo : EligibleTileBounds j h n) :
    Row (above h n) :=
  ⟨hgeo.gap_pos, hgeo.gap_lt_width.le, hgeo.gap_le_T.trans (by linarith only [T_pos])⟩

private theorem spawn_of_gap_bounds {j n : ℕ} {h : ℝ}
    (hn : M ≤ n) (hgeo : EligibleTileBounds j h n) : Spawn n (above h n) :=
  ⟨hn, row_of_gap_bounds hgeo, rfl, hgeo.gap_lt_initial, hgeo.gap_cube⟩

private theorem born_of_gap_bounds {k j n : ℕ} {h : ℝ}
    (hgeo : EligibleTileBounds j h n) (htop : h ≤ qTop k) : Born k (above h n) := by
  have hh : 0 < h := hgeo.width_pos.trans hgeo.width_lt_height
  have hratio : (above h n).h / h ≤ 0.00135 := hgeo.ratio_le.trans hgeo.ratio_cutoff.le
  have hbound := (div_le_iff₀ hh).1 hratio
  have hscaled := mul_le_mul_of_nonneg_left htop (by norm_num : (0 : ℝ) ≤ 0.00135)
  have hq : 0 < qTop k := b_pos (J₀_pos.trans_le (q_ge_J₀ k))
  exact ⟨row_of_gap_bounds hgeo, by linarith only [hbound, hscaled, hq]⟩

private theorem gap_label_of_tail {n : ℕ} (hn : M ≤ n) : J ≤ tbin n ∧ n ∈ labels (tbin n) := by
  have hphase : n ∈ tilePhase (phaseRank (tbin n)) := mem_tilePhase_iff.2 ⟨hn, rfl⟩
  obtain ⟨k, hk, hlabel⟩ := Finset.mem_biUnion.1 hphase
  have hJ : J ≤ k := (le_max_left _ _).trans (Finset.mem_Ico.1 hk).1
  have he : tbin n = k := ((mem_labels_iff hJ).1 hlabel).2.index
  exact he.symm ▸ ⟨hJ, hlabel⟩

private theorem hit_gap_bounds {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {h : Hit} (hh : h ∈ H) :
    Row h.1 ∧ M ≤ h.2 ∧ EligibleTileBounds (bin h.1.h) h.1.h h.2 := by
  have hr := (c.rows h.1 (c.hit_slot hh)).1
  have hM := (mem_decided.1 (c.hit_label hh)).1
  obtain ⟨k, hk, he, hn⟩ := (mem_choices_iff hr.index).1 (c.valid h hh)
  exact ⟨hr, hM, eligible_tile_bounds ((by decide : J₀ ≤ J).trans hr.index)
    hk hr.height he hn⟩

private theorem spare_gap_bounds {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {a : Spare} (ha : a ∈ S) :
    M ≤ a.1 ∧ EligibleTileBounds (mainBin a) (mainHt a.1 a.2) a.1 := by
  have hM := (mem_decided.1 (c.spare_label ha)).1
  obtain ⟨hk, hn⟩ := gap_label_of_tail hM
  have hk' : 45000 ≤ tbin a.1 := hk
  have hd := a.2.isLt
  have hj : J₀ ≤ mainBin a := by
    change 44981 ≤ tbin a.1 - (a.2.val + 4)
    omega
  have he : eligible (mainBin a) (tbin a.1) := by
    unfold eligible mainBin
    exact ⟨by omega, by omega⟩
  have hbin : InBin (mainBin a) (mainHt a.1 a.2) := by
    change InBin (mainBin a) (b (mainBin a))
    exact ⟨b_strict (J₀_pos.trans_le hj) (Nat.lt_succ_self _), le_rfl⟩
  exact ⟨hM, eligible_tile_bounds hj hk hbin he hn⟩

private theorem spawn_of_hit {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {h : Hit} (hh : h ∈ H) :
    Spawn h.2 (hitsGap h) := by
  obtain ⟨_, hn, hgeo⟩ := hit_gap_bounds c hh
  exact spawn_of_gap_bounds hn hgeo

private theorem spawn_of_spare {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) {a : Spare} (ha : a ∈ S) :
    Spawn a.1 (spareGap a) := by
  obtain ⟨hn, hgeo⟩ := spare_gap_bounds c ha
  exact spawn_of_gap_bounds hn hgeo

/-- Any selection of accounted occurrences preserves the distinct label sources and load bound. -/
theorem Account.quality {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S)
    {X : Multiset Hit} {Y : Multiset Spare} (hx : X ≤ H) (hy : Y ≤ S) :
    Quality (X.map hitsGap + Y.map spareGap) := by
  constructor
  · refine ⟨X.map Prod.snd + Y.map Prod.fst, ?_, ?_⟩
    · have hsrc : X.map Prod.snd + Y.map Prod.fst ≤ (decided i).val := by
        rw [← c.covered]
        exact add_le_add (Multiset.map_le_map hx) (Multiset.map_le_map hy)
      exact Multiset.nodup_of_le hsrc (decided i).nodup
    · have hX : Multiset.Rel Spawn (X.map Prod.snd) (X.map hitsGap) :=
        Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun _ hh =>
          spawn_of_hit c (Multiset.mem_of_le hx hh))
      have hY : Multiset.Rel Spawn (Y.map Prod.fst) (Y.map spareGap) :=
        Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun _ ha =>
          spawn_of_spare c (Multiset.mem_of_le hy ha))
      exact hX.add hY
  · intro l hl
    have hrows (r : Box) (hr : r ∈ H.map hitsGap + S.map spareGap) : Row r := by
      rcases Multiset.mem_add.1 hr with hH | hS
      · obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hH
        exact (spawn_of_hit c hh).2.1
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hS
        exact (spawn_of_spare c ha).2.1
    exact (load_mono (add_le_add (Multiset.map_le_map hx) (Multiset.map_le_map hy)) hrows l).trans
      (c.gap_load l hl)

theorem Account.quality_used {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (j : ℕ) :
    Quality (emitted j H S) :=
  c.quality (Multiset.filter_le _ _) (Multiset.filter_le _ _)

theorem Account.fresh_gaps {i k j : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (hj : j ∈ phase k)
    {N : Multiset ℕ} (hn : N ≤ mainList j S) :
    Fresh k ((stepH j H).map hitsGap + N.map (above (b j))) := by
  have ht : b j ≤ qTop k :=
    b_anti (J₀_pos.trans_le (q_ge_J₀ k)) (phase_mem_iff.1 hj).1
  intro r hr
  rcases Multiset.mem_add.1 hr with hH | hS
  · obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hH
    obtain ⟨hhH, hcut⟩ := Multiset.mem_filter.1 hh
    obtain ⟨hrow, _, hgeo⟩ := hit_gap_bounds c hhH
    have hhTop := hrow.height.2
    rw [hcut] at hhTop
    exact born_of_gap_bounds hgeo (hhTop.trans ht)
  · obtain ⟨n, hnN, rfl⟩ := Multiset.mem_map.1 hS
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hn hnN)
    obtain ⟨haS, hcut⟩ := Multiset.mem_filter.1 ha
    obtain ⟨_, hgeo⟩ := spare_gap_bounds c haS
    have hHt : mainHt a.1 a.2 = b j := by
      change b (mainBin a) = b j
      rw [hcut]
    simpa only [hHt] using born_of_gap_bounds hgeo (hHt.le.trans ht)

end HR


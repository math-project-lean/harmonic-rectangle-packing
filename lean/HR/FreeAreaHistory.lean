import HR.History
import HR.FreeArea
import HR.SpectrumSlots
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Multiset.UnionInter

namespace HR.Account

open Finset

variable {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
  {H : Multiset Hit} {S : Multiset Spare}

private theorem history_tile_height_pos (n : ℕ) : 0 < (tile n).h := by
  unfold tile
  positivity

private theorem history_tail_bin {n : ℕ} (hn : M ≤ n) : J ≤ tbin n := by
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast M_pos
  have hnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hheight : (tile n).h ≤ 1 / (M : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hM (by linarith only [hnR])
  apply le_bin (history_tile_height_pos n)
  simpa only [castM, b_J, T] using hheight

private theorem history_hit_eligible (c : Account i A U H S)
    {h : Hit} (hh : h ∈ H) : eligible (bin h.1.h) (tbin h.2) := by
  have hr := (c.rows h.1 (c.hit_slot hh)).1
  obtain ⟨k, hk, he, hn⟩ := (mem_choices_iff hr.index).mp (c.valid h hh)
  have hbin : tbin h.2 = k := ((mem_labels_iff hk).mp hn).2.index
  rwa [hbin]

private theorem history_used_le_decided (c : Account i A U H S) (j : ℕ) :
    used j H S ≤ (decided i).val := by
  rw [← c.covered]
  exact add_le_add (Multiset.map_le_map (Multiset.filter_le _ _))
    (Multiset.map_le_map (Multiset.filter_le _ _))

private theorem history_used_tail (c : Account i A U H S)
    {n j : ℕ} (hn : n ∈ used j H S) : M ≤ n :=
  (mem_decided.mp (Finset.mem_val.mp (Multiset.mem_of_le (c.history_used_le_decided j) hn))).1

theorem used_nodup (c : Account i A U H S) (j : ℕ) : (used j H S).Nodup :=
  Multiset.nodup_of_le (c.history_used_le_decided j) (decided i).nodup

theorem played_nodup (c : Account i A U H S) (j : ℕ) : (played j H S).Nodup := by
  refine Multiset.nodup_add.mpr ⟨(Ico 1 M).nodup, c.used_nodup j, ?_⟩
  refine Multiset.disjoint_left.mpr ?_
  intro n hn hused
  exact (mem_Ico.mp (Finset.mem_val.mp hn)).2.not_ge (c.history_used_tail hused)

private theorem history_played_pos (c : Account i A U H S)
    {n j : ℕ} (hn : n ∈ played j H S) : 1 ≤ n := by
  rcases Multiset.mem_add.mp hn with hprefix | hused
  · exact (mem_Ico.mp (Finset.mem_val.mp hprefix)).1
  · exact M_pos.trans_le (c.history_used_tail hused)

/-- A placement before bin j can use a label only below bin j + 19. -/
private theorem history_used_bin_lt (c : Account i A U H S)
    {j n : ℕ} (hn : n ∈ used j H S) : tbin n < j + 19 := by
  rcases Multiset.mem_add.mp hn with hhMap | haMap
  · obtain ⟨h, hhUsed, rfl⟩ := Multiset.mem_map.mp hhMap
    obtain ⟨hh, hcut⟩ := Multiset.mem_filter.mp hhUsed
    have htop := (c.history_hit_eligible hh).2
    omega
  · obtain ⟨a, haUsed, rfl⟩ := Multiset.mem_map.mp haMap
    obtain ⟨_, hcut⟩ := Multiset.mem_filter.mp haUsed
    change tbin a.1 - (a.2.val + 4) < j at hcut
    have ha16 := a.2.isLt
    omega

theorem played_lower (c : Account i A U H S) {j : ℕ} (hj : J₀ ≤ j)
    {Q : Multiset ℕ} (hq : Q ≤ played (j + 1) H S) :
    (0.998 : ℝ) * b j < 1 - area (Q.map tile) := by
  have hnodup := Multiset.nodup_of_le hq (c.played_nodup (j + 1))
  have hp : ∀ n ∈ Q.toFinset, 1 ≤ n ∧ (n < M ∨ b (j + 20) < (tile n).h) := by
    intro n hn
    have hplayed := Multiset.mem_of_le hq (Multiset.mem_toFinset.mp hn)
    refine ⟨c.history_played_pos hplayed, ?_⟩
    rcases Multiset.mem_add.mp hplayed with hprefix | hused
    · exact .inl (mem_Ico.mp (Finset.mem_val.mp hprefix)).2
    · right
      have hbin := c.history_used_bin_lt hused
      by_contra! hheight
      have hlower : j + 20 ≤ tbin n := le_bin (history_tile_height_pos n) hheight
      omega
  simpa only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup] using
    (tail_area_lower hj hp)

theorem played_complete (c : Account i A U H S) {n j : ℕ} (hn : 1 ≤ n)
    (hk : n < M ∨ tbin n < j) (hi : j ≤ q i) : n ∈ played j H S := by
  apply Multiset.mem_add.mpr
  by_cases hnM : n < M
  · exact .inl (Finset.mem_val.mpr (mem_Ico.mpr ⟨hn, hnM⟩))
  · right
    have hM : M ≤ n := Nat.le_of_not_gt hnM
    have hbin := hk.resolve_left hnM
    have hq : tbin n < q i := hbin.trans_le hi
    have hiPos : 0 < i := by
      by_contra! hzero
      have he : i = 0 := by omega
      subst i
      change tbin n < J₀ at hq
      exact hq.not_ge ((by decide : J₀ ≤ J).trans (history_tail_bin hM))
    have hdecided := mem_decided.mpr ⟨hM, (phaseRank_lt_iff hiPos).mpr hq⟩
    have hall : n ∈ H.map Prod.snd + S.map Prod.fst := by
      rw [c.covered]
      exact Finset.mem_val.mpr hdecided
    apply Multiset.mem_add.mpr
    rcases Multiset.mem_add.mp hall with hhMap | haMap
    · obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hhMap
      have hlo := (c.history_hit_eligible hh).1
      exact .inl (Multiset.mem_map_of_mem _
        (Multiset.mem_filter.mpr ⟨hh, by omega⟩))
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp haMap
      have hmain : mainBin a ≤ tbin a.1 := Nat.sub_le _ _
      exact .inr (Multiset.mem_map_of_mem _
        (Multiset.mem_filter.mpr ⟨ha, hmain.trans_lt hbin⟩))

theorem played_upper (c : Account i A U H S) {j : ℕ} (hj : J₀ ≤ j) (hi : j ≤ q i) :
    1 - area ((played j H S).map tile) ≤ b j / (1 - b j) := by
  have hpos : ∀ n ∈ (played j H S).toFinset, 1 ≤ n :=
    fun _ hn => c.history_played_pos (Multiset.mem_toFinset.mp hn)
  have hcomplete (n : ℕ) (hn : 1 ≤ n) (hcut : n < M ∨ b j < (tile n).h) :
      n ∈ (played j H S).toFinset :=
    Multiset.mem_toFinset.mpr
      (c.played_complete hn (hcut.imp id (bin_lt (J₀_pos.trans_le hj))) hi)
  simpa only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (c.played_nodup j)] using
    (tail_area_upper hj hpos hcomplete)

private theorem history_used_zero (c : Account i A U H S) :
    usedH J₀ H = 0 ∧ usedS J₀ S = 0 := by
  constructor <;> apply Multiset.eq_zero_of_forall_notMem
  · intro h hh
    obtain ⟨hh, hcut⟩ := Multiset.mem_filter.mp hh
    have hr := (c.rows h.1 (c.hit_slot hh)).1
    exact hcut.not_ge ((by decide : J₀ ≤ J).trans hr.index)
  · intro a ha
    obtain ⟨ha, hcut⟩ := Multiset.mem_filter.mp ha
    have hk := history_tail_bin (mem_decided.mp (c.spare_label ha)).1
    have hd := a.2.isLt
    change 45000 ≤ tbin a.1 at hk
    change tbin a.1 - (a.2.val + 4) < 44981 at hcut
    omega

theorem played_zero (c : Account i A U H S) : played J₀ H S = (Ico 1 M).val := by
  obtain ⟨hH, hS⟩ := c.history_used_zero
  simp [played, used, hH, hS]

theorem emitted_zero (c : Account i A U H S) : emitted J₀ H S = 0 := by
  obtain ⟨hH, hS⟩ := c.history_used_zero
  simp [emitted, hH, hS]

end HR.Account
import HR.History
import HR.SpectrumSlots
import HR.SpectrumSlotsGeometry
import HR.FirstPressure

/-! Physical bin slices of the planning account. -/

noncomputable section

namespace HR

private theorem schedule_choice_eligible {j n : ℕ} (hj : J ≤ j) (hn : n ∈ choices j) :
    eligible j (tbin n) := by
  obtain ⟨k, hk, he, hn⟩ := (mem_choices_iff hj).mp hn
  rw [tbin, ((mem_labels_iff hk).mp hn).2.index]
  exact he

private theorem schedule_phase_label {i n : ℕ} (hn : n ∈ tilePhase i) :
    J ≤ tbin n ∧ n ∈ labels (tbin n) := by
  rw [tilePhase] at hn
  obtain ⟨k, hk, hn⟩ := Finset.mem_biUnion.mp hn
  have hkJ : J ≤ k := (le_max_left _ _).trans (Finset.mem_Ico.mp hk).1
  have hbin : tbin n = k := ((mem_labels_iff hkJ).mp hn).2.index
  rw [hbin]
  exact ⟨hkJ, hn⟩

private theorem schedule_main_bin {a : Spare} (hk : J ≤ tbin a.1) :
    J₀ ≤ mainBin a ∧ eligible (mainBin a) (tbin a.1) := by
  have hd := a.2.isLt
  have hJ : J = J₀ + 19 := rfl
  rw [hJ] at hk
  unfold mainBin eligible
  omega

/-- Every slot of a sufficiently early physical bin has a committed hit. -/
theorem ready_step {i j : ℕ} {R : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare}
    (c : Account i (slots (early i R)) U H S) (hj : J₀ ≤ j)
    (hi : phaseRank j + 2 ≤ i) :
    (stepH j H).map Prod.fst = slots (now j R) := by
  have hU : (U.map Prod.fst).filter (fun r : Box => bin r.h = j) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro r hr hjr
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨haA, hpool, hsub⟩ := c.waiting a ha
    have hJ : J ≤ j := by simpa only [hjr] using (c.rows _ haA).1.index
    have hne : a.2.Nonempty := Finset.card_pos.mp
      ((show 0 < 1024 by decide).trans_le (pools_size hpool).1)
    obtain ⟨n, hn⟩ := hne
    have hChoice : n ∈ choices j := by simpa only [slotSet, hjr] using hsub hn
    obtain ⟨k, hk, hkPhase, hLabels⟩ := pools_bin hpool
    have hnBin : tbin n = k := ((mem_labels_iff hk).mp (hLabels hn)).2.index
    have he : eligible j k := hnBin ▸ schedule_choice_eligible hJ hChoice
    have hk₀ : J₀ ≤ k := hj.trans ((Nat.le_add_right j 4).trans he.1)
    have hkRank : phaseRank k = i := (phaseRank_eq_iff hk₀).mpr hkPhase
    have hdelay := (eligible_phaseRank he).2
    omega
  have hNow : (now j R).filter (fun r : Box => phaseRank (bin r.h) < i) = now j R := by
    apply Multiset.filter_eq_self.mpr
    intro r hr
    have hbin : bin r.h = j := Multiset.of_mem_filter (p := fun r : Box => bin r.h = j) hr
    rw [hbin]
    omega
  have hSlots : (slots (early i R)).filter (fun r : Box => bin r.h = j) =
      slots (now j R) := by
    rw [← slots_filter, early, Multiset.filter_comm]
    exact congrArg slots hNow
  have h := congrArg (Multiset.filter (fun r : Box => bin r.h = j)) c.seats
  rw [Multiset.filter_add, hU, add_zero, Multiset.filter_map] at h
  exact h.trans hSlots

private theorem schedule_before_placement {i j k : ℕ} (hk : J₀ ≤ k)
    (hphase : i ≤ phaseRank k + 1) (hij : j = J₀ ∨ (0 < i ∧ j ≤ q (i - 1))) :
    j ≤ k := by
  rcases hij with rfl | ⟨_, hj⟩
  · exact hk
  · have hq := (phase_mem_iff.mp (phaseRank_mem hk)).1
    exact hj.trans ((q_strictMono.monotone (show i - 1 ≤ phaseRank k by omega)).trans hq)

/-- Adding the assignments of one tile phase leaves the earlier physical history intact. -/
theorem later_unchanged {i j : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H D : Multiset Hit} {S E : Multiset Spare} (c : Account (i + 1) A U (H + D) (S + E))
    (hd : D.map Prod.snd + E.map Prod.fst = (tilePhase i).val)
    (hij : j = J₀ ∨ (0 < i ∧ j ≤ q (i - 1))) :
    played j (H + D) (S + E) = played j H S ∧ emitted j (H + D) (S + E) = emitted j H S := by
  have hD : usedH j D = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro h hh
    have hhAll : h ∈ H + D := Multiset.mem_add.mpr (.inr hh)
    have hn : h.2 ∈ tilePhase i := by
      rw [← Finset.mem_val, ← hd]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hh))
    have hrow := (c.rows _ (c.hit_slot hhAll)).1
    have he := schedule_choice_eligible hrow.index (c.valid h hhAll)
    have hphase := (eligible_phaseRank he).2
    rw [(mem_tilePhase_iff.mp hn).2] at hphase
    exact not_lt.mpr (schedule_before_placement ((show J₀ ≤ J by decide).trans hrow.index)
      hphase hij)
  have hE : usedS j E = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    have hn : a.1 ∈ tilePhase i := by
      rw [← Finset.mem_val, ← hd]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ ha))
    obtain ⟨hj₀, he⟩ := schedule_main_bin (a := a) (schedule_phase_label hn).1
    have hphase := (eligible_phaseRank he).2
    rw [(mem_tilePhase_iff.mp hn).2] at hphase
    exact not_lt.mpr (schedule_before_placement hj₀ hphase hij)
  have hH : usedH j (H + D) = usedH j H := by
    calc
      _ = usedH j H + usedH j D := Multiset.filter_add (fun h : Hit => bin h.1.h < j) H D
      _ = _ := by rw [hD, add_zero]
  have hS : usedS j (S + E) = usedS j S := by
    calc
      _ = usedS j S + usedS j E := Multiset.filter_add (fun a : Spare => mainBin a < j) S E
      _ = _ := by rw [hE, add_zero]
  exact ⟨by simp only [played, used, hH, hS], by simp only [emitted, hH, hS]⟩

/-- A spare label fits strictly inside its nominal reservoir strip. -/
theorem main_fit {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S)
    (j : ℕ) (n : ℕ) (hn : n ∈ mainList j S) :
    0 < (tile n).h ∧ (tile n).h < (tile n).w ∧ (tile n).w < b j := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hn
  have hj : mainBin a = j := Multiset.of_mem_filter (p := fun a : Spare => mainBin a = j) ha
  subst j
  have haS : a ∈ S := Multiset.mem_of_mem_filter ha
  have hdec := c.spare_label haS
  rw [decided] at hdec
  obtain ⟨_, _, hn⟩ := Finset.mem_biUnion.mp hdec
  obtain ⟨ht, hlabel⟩ := schedule_phase_label hn
  obtain ⟨hj₀, he⟩ := schedule_main_bin (a := a) ht
  have hstrip : InBin (mainBin a) (b (mainBin a)) :=
    ⟨b_strict (J₀_pos.trans_le hj₀) (Nat.lt_succ_self _), le_rfl⟩
  have hfit := (eligible_tile_bounds hj₀ ht hstrip he hlabel).width_lt_height
  have hnPos : 0 < (a.1 : ℝ) := by
    exact_mod_cast M_pos.trans_le ((mem_labels_iff ht).mp hlabel).1
  refine ⟨by unfold tile; positivity, ?_, hfit⟩
  exact one_div_lt_one_div_of_lt hnPos (lt_add_of_pos_right _ zero_lt_one)

/-- The physical gaps from the spare assignments are the gaps above the strip's labels. -/
theorem main_gaps (j : ℕ) (S : Multiset Spare) :
    (stepS j S).map spareGap = (mainList j S).map (above (b j)) := by
  rw [mainList, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  have hj : mainBin a = j := Multiset.of_mem_filter (p := fun a : Spare => mainBin a = j) ha
  change above (b (mainBin a)) a.1 = above (b j) a.1
  rw [hj]

#print axioms ready_step
#print axioms later_unchanged
#print axioms main_fit
#print axioms main_gaps

end HR

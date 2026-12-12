import HR.Funding
import HR.StartSchedule
import HR.History

/-! Multiset restrictions for an incomplete physical bin. -/

noncomputable section

namespace HR

private theorem lift_submultiset {α β : Type*} (f : α → β) {s : Multiset α}
    {N : Multiset β} (h : N ≤ s.map f) : ∃ T ≤ s, T.map f = N := by
  obtain ⟨rest, hmap⟩ := Multiset.le_iff_exists_add.mp h
  have hrel : Multiset.Rel (fun a b => f a = b) s (N + rest) := by
    rw [← hmap]
    exact Multiset.rel_map_left.mp Multiset.rel_eq_refl
  obtain ⟨T, U, hT, _, hs⟩ := Multiset.rel_add_right.mp hrel
  exact ⟨T, Multiset.le_iff_exists_add.mpr ⟨U, hs⟩,
    Multiset.rel_eq.mp (Multiset.rel_map_left.mpr hT)⟩

private theorem filter_before_succ {α : Type*} (f : α → ℕ) (j : ℕ) (T : Multiset α) :
    T.filter (fun a => f a < j) + T.filter (fun a => f a = j) =
      T.filter (fun a => f a < j + 1) := by
  rw [Multiset.filter_add_filter]
  have hdisjoint : T.filter (fun a => f a < j ∧ f a = j) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ _ ⟨hlt, heq⟩ => hlt.ne heq
  rw [hdisjoint, add_zero]
  exact Multiset.filter_congr fun _ _ => Nat.lt_succ_iff_lt_or_eq.symm

private theorem usedH_split (j : ℕ) (H : Multiset Hit) :
    usedH j H + stepH j H = usedH (j + 1) H :=
  filter_before_succ (fun h : Hit => bin h.1.h) j H

private theorem usedS_split (j : ℕ) (S : Multiset Spare) :
    usedS j S + stepS j S = usedS (j + 1) S :=
  filter_before_succ mainBin j S

/-- Earlier gaps and the gaps of a partial current bin come from submultisets of
the account's hit and spare occurrences. -/
theorem partial_gap_restrict (j : ℕ) (H : Multiset Hit) (S : Multiset Spare)
    {N : Multiset ℕ} (hn : N ≤ mainList j S) :
    ∃ X Y, X ≤ H ∧ Y ≤ S ∧
      emitted j H S + ((stepH j H).map hitsGap + N.map (above (b j))) =
        X.map hitsGap + Y.map spareGap := by
  obtain ⟨V, hV, hVN⟩ := lift_submultiset Prod.fst (s := stepS j S) hn
  have hgap : V.map spareGap = N.map (above (b j)) := by
    rw [← hVN, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a ha
    have hbin : mainBin a = j :=
      Multiset.of_mem_filter (p := fun a : Spare => mainBin a = j) (Multiset.mem_of_le hV ha)
    change above (b (mainBin a)) a.1 = above (b j) a.1
    rw [hbin]
  refine ⟨usedH j H + stepH j H, usedS j S + V, ?_, ?_, ?_⟩
  · rw [usedH_split]
    exact Multiset.filter_le _ _
  · calc
      usedS j S + V ≤ usedS j S + stepS j S := add_le_add le_rfl hV
      _ = usedS (j + 1) S := usedS_split j S
      _ ≤ S := Multiset.filter_le _ _
  · simp only [emitted, Multiset.map_add, hgap]
    ac_rfl

/-- All placements at the current physical bin extend the played labels to the
next bin. -/
theorem partial_label_eq (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :
    played j H S + (stepH j H).map Prod.snd + mainList j S = played (j + 1) H S := by
  simp only [played, used, mainList, ← usedH_split j H, ← usedS_split j S, Multiset.map_add]
  ac_rfl

/-- Playing only some spare labels in the current bin retains a submultiset of
the labels played at the next bin. -/
theorem partial_label_restrict (j : ℕ) (H : Multiset Hit) (S : Multiset Spare)
    {N : Multiset ℕ} (hn : N ≤ mainList j S) :
    played j H S + (stepH j H).map Prod.snd + N ≤ played (j + 1) H S := by
  rw [← partial_label_eq j H S]
  exact add_le_add le_rfl hn

#print axioms partial_gap_restrict
#print axioms partial_label_restrict
#print axioms partial_label_eq

end HR

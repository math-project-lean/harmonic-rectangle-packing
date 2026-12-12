import HR.GridFixedFast
import HR.Execute
import HR.ScanProof

namespace HR.Fixed

/-- A successful grid step places the extracted labels and logs its holes. -/
theorem gridStep_sound {P R : Rect} {s v : Store} {p q : Array ℕ} {n r c : ℕ} {Y : Side}
    (h : Prefix P n ⟨s, p, none⟩)
    (he : gridStep P s p r c Y = some (R, v, q)) :
    Prefix R n ⟨v, q, none⟩ := by
  let front := p.extract 0 (r * c)
  let back := p.extract (r * c) p.size
  change (if Y.lo ≤ Y.hi ∧ Y.hi ≤ P.w.lo ∧ GridFixed.Fast.fit r c front P.h Y = true then
    some (Rect.ordered P.h (P.w.sub Y), GridFixed.Fast.run Store.log s r c front P.h Y, back)
    else none) = some (R, v, q) at he
  split at he
  · rename_i hgate
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hYord, hYfit, hfit⟩ := hgate
    have hfront : front.toList = p.toList.take (r * c) := by
      simp [front, List.extract]
    have hback : back.toList = p.toList.drop (r * c) := by
      simp only [back, Array.toList_extract, List.extract]
      apply List.take_of_length_le
      simp
    have hlabels : front.toList ++ back.toList = p.toList := by
      rw [hfront, hback, List.take_append_drop]
    have hpairs : (front.toList ++ back.toList).Pairwise (· < ·) := by
      rw [hlabels]
      exact h.1
    obtain ⟨hfirst, hrest, _⟩ := List.pairwise_append.mp hpairs
    have hpos : ∀ m ∈ front.toList, 0 < m := by
      intro m hm
      have hin : m ∈ p.toList := by
        rw [← hlabels]
        exact List.mem_append.mpr (Or.inl hm)
      exact (h.held_mem hin).1
    have hcheck := GridFixed.Fast.fit_sound hfit hpos (List.isChain_iff_pairwise.mpr hfirst)
    obtain ⟨_, N, b, F, hN, hb, hPart, hReady⟩ := h
    let y : ℝ := (Y.lo : ℝ) / (Q : ℝ)
    have hY : Y.Holds y :=
      ⟨(Side.exact_holds Y.lo).1, (Side.exact_holds Y.lo).2.trans (Nat.cast_le.mpr hYord)⟩
    let leftover : Box := ⟨b.h, b.w - y⟩
    have hreserve : (Rect.ordered P.h (P.w.sub Y)).Holds leftover.sorted :=
      Rect.ordered_holds hb.2 (Side.sub_holds_of_bounds hb.1 hY hYfit)
    have hcut : Part {b} ({⟨b.h, y⟩} + {leftover}) :=
      (Part.swap b).trans (Part.splitH b.swap (Side.nonneg_of_holds hY) (Side.le_of_holds hY hb.1 hYfit))
    let g := Grid.Layout.ofLabels r c front.toList b.h y
    let G : Multiset Box := GridFixed.realHoles g
    obtain ⟨_, hholes, hmove, harea⟩ := GridFixed.sound hcheck hb.2 hY
    have hgrid : Part {⟨b.h, y⟩} ((front.toList : Multiset ℕ).map HR.tile + G) :=
      ⟨hmove, harea.trans (by simp [Box.area])⟩
    have hreplace := hcut.trans (hgrid.parallel (Part.sort leftover))
    refine ⟨hrest, N + (front.toList : Multiset ℕ), leftover.sorted, F + G, ?_, hreserve, ?_, ?_⟩
    · change (N + (front.toList : Multiset ℕ)) + (back.toList : Multiset ℕ) = _
      rw [add_assoc, Multiset.coe_add, hlabels]
      exact hN
    · refine hPart.trans (((hreplace.extraLeft (N.map HR.tile)).extra F).trans (Part.congr ?_))
      rw [Multiset.map_add]
      ac_rfl
    · change Ready s F at hReady
      change Ready (GridFixed.Fast.run Store.log s r c front P.h Y) (F + G)
      obtain ⟨zs, hperm, hrun⟩ := GridFixed.Fast.run_eq Store.log s hcheck
      have hbag : (zs : Multiset Rect) = GridFixed.holes r c front P.h Y :=
        Multiset.coe_eq_coe.mpr hperm
      have hrel : Multiset.Rel Rect.Holds (zs : Multiset Rect) G := by
        rw [hbag]
        exact forall₂_rel hholes
      rw [hrun]
      exact hReady.logList hrel
  · contradiction

end HR.Fixed

import HR.PhysicalBase
import HR.SplitErrorFunds
import HR.FreeAreaHistory
import HR.FirstPressure

/-! The area contradiction, including the virtual final split. The calculation
uses only pieces that have already been cut, even within the current bin. -/
noncomputable section
namespace HR

variable {P : Box} {A E₀ : Multiset Box} {k j : ℕ} {U : Multiset Offer}
  {H : Multiset Hit} {S : Multiset Spare} {D C E : Multiset Box}
  {N : Multiset ℕ} {C' Q W : Multiset Box}

theorem Trial.quality (t : Trial P A E₀ k j H S D C E N C' Q W)
    (w : Book P A E₀ k j (k+2) U H S D C E) :
    Quality (nextGaps j H S N) := by
  obtain ⟨X,Y,hx,hy,he⟩ := partial_gap_restrict j H S t.sub
  rw [nextGaps, addedGaps, he]
  exact w.plan.quality hx hy

theorem future_last {A G D F : Multiset Box} (h : future j F = F) :
    future j (allRows A G (D+F)) = future j (allRows A G D) + F := by
  unfold future at *
  simp only [allRows, Multiset.filter_add,h,add_assoc]

private theorem square_area : area {sq} = 1 := by simp [sq,Box.area]

/-- There can be no first insufficient strip. -/
theorem Trial.complete (t : Trial P A E₀ k j H S D C E N C' Q W)
    (w : Book P A E₀ k j (k+2) U H S D C E) (hs : Seed P A E₀) (hj : j ∈ phase k) :
    N = mainList j S := by
  by_contra h
  obtain ⟨hj₀,hq⟩ := bin_limits hj
  have hc := t.shortfall h
  obtain ⟨hu,hv⟩ := columns_fail (C:=C) (E:=W) hs.reservoir hj₀
    (by simpa only [hc,longSum,shortSum,Multiset.map_zero,Multiset.sum_zero,add_zero] using t.chargeR)
    (by simpa only [hc,longSum,shortSum,Multiset.map_zero,Multiset.sum_zero,add_zero] using t.chargeS)
  have hf := t.balance _ _ hu hv
  obtain ⟨F,hp,hF,hb⟩ := hf.split hq t.roots
  have hd : ∀ r ∈ D+F, Row r := by
    intro r hr
    exact (Multiset.mem_add.mp hr).elim (w.splitRows r) (hF.rows r)
  let R := allRows A (nextGaps j H S N) (D+F)
  have hr : ∀ r ∈ R, Row r := allRows_rows hs (t.quality w) hd
  have hl : ∀ l, J ≤ l → load l R ≤ 0.98 :=
    hb.bound hs (t.quality w) hd (by simp) le_rfl le_rfl
  have hup : area (future (j+1) R) < 0.982 * b j := by
    apply free_area_bound hj₀
    · intro r hm
      obtain ⟨hr',hbr⟩ := Multiset.mem_filter.mp hm
      exact ⟨hr r hr', le_trans (Nat.le_succ j) hbr⟩
    · exact fun l hll => (load_mono (Multiset.filter_le _ _) hr l).trans (hl l hll)
  have hlo : 0.998*b j < 1 - area ((nextLabels j H S N).map tile) :=
    w.plan.played_lower hj₀ (partial_label_restrict j H S t.sub)
  have hid : area (future (j+1) R) + area ((nextLabels j H S N).map tile) = 1 := by
    have h' := t.fit.eq
    rw [hc,add_zero,area_add, ← hp.eq] at h'
    unfold R
    rw [future_last (hF.future hq),area_add]
    rw [area_add,square_area] at h'
    linarith
  linarith [b_pos (J₀_pos.trans_le hj₀)]

theorem Book.bin_step (w : Book P A E₀ k j (k+2) U H S D C E)
    (hs : Seed P A E₀) (hj : j ∈ phase k) :
    ∃ C' E', Book P A E₀ k (j+1) (k+2) U H S D C' E' := by
  obtain ⟨hj₀,hq⟩ := bin_limits hj
  obtain ⟨N,C₁,Q₁,W₁,t⟩ := w.trial hs hj
  have hn := t.complete w hs hj
  have he : nextGaps j H S N = emitted (j+1) H S := by
    rw [hn,emitted_succ]; rfl
  have hp : nextLabels j H S N = played (j+1) H S := by
    rw [hn,played_succ]; rfl
  have hfit := t.fit
  rw [he,hp] at hfit
  have cArea : area C₁ ≤ b (j+1) / (1-b (j+1)) := by
    apply le_trans _ (w.plan.played_upper (le_trans hj₀ (Nat.le_succ _)) hq)
    have h' := hfit.eq
    rw [area_add,area_add,area_add,square_area] at h'
    have r0 : 0 ≤ area (future (j+1) (allRows A (emitted (j+1) H S) D)) := by
      apply area_nonneg
      intro r hr
      have hrr := allRows_rows hs (w.plan.quality_used (j+1)) w.splitRows r
        (Multiset.mem_filter.mp hr).1
      exact ⟨hrr.1.le.trans hrr.2.1,hrr.1.le⟩
    have e0 : 0 ≤ area (E+Q₁+W₁) := by
      apply area_nonneg
      intro e e'
      have hh := t.roots e e'
      exact ⟨hh.1.le.trans hh.2.1,hh.1.le⟩
    linarith
  obtain ⟨Y,hm,hy,hu,hv⟩ :=
    columns_advance hs.reservoir hj₀ t.columns t.chargeR t.chargeS cArea
  refine ⟨Y,E+Q₁+W₁,?_,w.splitRows,hy,t.roots,?_,?_⟩
  · have hnew : early (k+2) (allRows A (emitted (j+1) H S) D) =
        early (k+2) (allRows A (emitted j H S) D) := by
      rw [←he,nextGaps]
      have hem := t.fresh.early
      unfold early at *
      simp only [allRows,Multiset.filter_add,hem,add_zero]
    rw [hnew]
    exact w.plan
  · rw [←he]
    exact t.balance _ _ hu hv
  · exact hfit.trans ((hm.extraLeft _).extra _)

end HR

import HR.Book
import HR.RoundingAdvance
import HR.StartSchedule
import HR.FirstPressure
import HR.FirstHistory
import HR.SpectrumGaps
import HR.SplitErrorFunds

noncomputable section

namespace HR

private theorem advanceScheduled {i : ℕ} {R : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i (slots (early i R)) U H S)
    (hrows : ∀ r ∈ R, Row r) (hc : ∀ n, pressure (slots R) n ≤ 0.98) :
    ∃ (U' : Multiset Offer) (Hnew : Multiset Hit) (Snew : Multiset Spare),
      Account (i + 1) (slots (early (i + 1) R)) U' (H + Hnew) (S + Snew) ∧
      Hnew.map Prod.snd + Snew.map Prod.fst = (tilePhase i).val := by
  have hslots : slots (early (i + 1) R) = slots (early i R) + slots (due i R) := by
    rw [early_decomp, slots_add]
  have hdue (r : Box) (hr : r ∈ slots (due i R)) :
      Row r ∧ phaseRank (bin r.h) = i := by
    have hm := mem_slots (A := due i R) hr
    change r ∈ R.filter (fun a : Box => phaseRank (bin a.h) = i) at hm
    obtain ⟨hmem, hrank⟩ := Multiset.mem_filter.mp hm
    exact ⟨hrows r hmem, hrank⟩
  have hp (n : ℕ) : pressure (slots (early i R) + slots (due i R)) n ≤ 0.98 := by
    rw [← hslots]
    have hsub : early (i + 1) R ≤ R := by
      unfold early
      exact Multiset.filter_le (fun r : Box => phaseRank (bin r.h) < i + 1) R
    exact (pressure_mono (slots_mono hsub) n).trans (hc n)
  rw [hslots]
  exact c.advance (slots (due i R)) hdue hp

/-- Advance the plan by one phase at a fixed physical cutoff. -/
theorem Book.plan_next {P : Box} {A E₀ : Multiset Box} {k j i : ℕ}
    {U : Multiset Offer} {H : Multiset Hit} {S : Multiset Spare}
    {D C E : Multiset Box} (w : Book P A E₀ k j i U H S D C E)
    (hs : Seed P A E₀) (hj : J₀ ≤ j)
    (hi : j = J₀ ∨ (0 < i ∧ j ≤ q (i - 1))) :
    ∃ U' H' S', Book P A E₀ k j (i + 1) U' H' S' D C E := by
  let R := allRows A (emitted j H S) D
  have hq := w.plan.quality_used j
  have hrows : ∀ r ∈ R, Row r := allRows_rows hs hq w.splitRows
  obtain ⟨hu, hv⟩ := columns_budget hs.reservoir hj w.columns
  have hload (l : ℕ) (hl : J ≤ l) : load l R ≤ 0.98 :=
    w.balance.bound hs hq w.splitRows w.roots hu hv l hl
  have hc : Account i (slots (early i R)) U H S := w.plan
  have hp : ∀ n, pressure (slots R) n ≤ 0.98 := pressure_bound (R := R) hrows hload
  obtain ⟨U', Hnew, Snew, hplan, hlabels⟩ := advanceScheduled (R := R) hc hrows hp
  obtain ⟨hplayed, hemitted⟩ := later_unchanged (j := j) hplan hlabels hi
  refine ⟨U', H + Hnew, S + Snew, ?_⟩
  refine
    { plan := ?_
      splitRows := w.splitRows
      columns := w.columns
      roots := w.roots
      balance := ?_
      fit := ?_ }
  · rw [hemitted]
    exact hplan
  · rw [hemitted]
    exact w.balance
  · unfold floorPlan
    rw [hplayed, hemitted]
    exact w.fit

end HR

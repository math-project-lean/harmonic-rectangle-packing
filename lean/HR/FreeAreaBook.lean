import HR.Book
import HR.ReservoirStart
import HR.FreeAreaHistory
import HR.EndAverageFunds
import HR.SplitErrorFunds
import HR.FirstHistory

namespace HR

/-- Initialize the geometry and expenditure books from the seed partition. -/
theorem book_start {P : Box} {A E₀ : Multiset Box} (hs : Seed P A E₀) :
    ∃ C, Book P A E₀ 0 J₀ 0 0 0 0 0 C E₀ := by
  obtain ⟨C, hpart, hcolumns, hR, hS⟩ := columns_start_eq hs.reservoir
  have hfuture : future J₀ A = A := by
    apply Multiset.filter_eq_self.mpr
    intro r hr
    exact (show J₀ ≤ J by decide).trans (hs.ordinary r hr).1.index
  have hplayed := Account.empty.played_zero
  have hemit := Account.empty.emitted_zero
  refine ⟨C, ⟨?_, ?_, hcolumns, seed_roots hs, ?_, ?_⟩⟩
  · simpa [early, slots] using Account.empty
  · simp
  · simpa only [hemit, hR, hS] using Funds.start hs
  · have hbase : Part {sq} (startTiles + A + E₀ + {P}) :=
      hs.fit.trans (Part.congr (by ac_rfl))
    rw [floorPlan, hplayed, hemit]
    simp only [allRows, add_zero, hfuture]
    change Part {sq} (startTiles + A + C + E₀)
    exact (hbase.trans (hpart.extraLeft _)).trans (Part.congr (by ac_rfl))

/-- Split the pending ends at the physical phase boundary while preserving the planned slots. -/
theorem Book.end_batch {P : Box} {A E₀ : Multiset Box} {k : ℕ}
    {U : Multiset Offer} {H : Multiset Hit} {S : Multiset Spare}
    {D C E : Multiset Box}
    (w : Book P A E₀ k (q (k + 1)) (k + 2) U H S D C E) :
    ∃ D', Book P A E₀ (k + 1) (q (k + 1)) (k + 2) U H S D' C 0 := by
  have hj : q (k + 1) ≤ q (k + 2) := q_strictMono.monotone (by omega)
  obtain ⟨F, hpart, hF, hbalance⟩ := w.balance.split hj w.roots
  have hearly (R : Multiset Box) : early (k + 2) (R + F) = early (k + 2) R := by
    have h := hF.early
    unfold early at *
    simp only [Multiset.filter_add, h, add_zero]
  have hfuture (R : Multiset Box) :
      future (q (k + 1)) (R + F) = future (q (k + 1)) R + F := by
    have h := hF.future hj
    unfold future at *
    simp only [Multiset.filter_add, h]
  refine ⟨D + F, ⟨?_, ?_, w.columns, ?_, hbalance, ?_⟩⟩
  · simpa only [allRows, ← add_assoc, hearly] using w.plan
  · intro r hr
    exact (Multiset.mem_add.mp hr).elim (w.splitRows r) (hF.rows r)
  · simp
  · have hplan : floorPlan A (q (k + 1)) H S (D + F) C 0 =
        (played (q (k + 1)) H S).map tile +
          future (q (k + 1)) (allRows A (emitted (q (k + 1)) H S) D) + C + F := by
      simp only [floorPlan, allRows, ← add_assoc, hfuture, add_zero]
      ac_rfl
    rw [hplan]
    exact w.fit.trans (hpart.extraLeft _)

end HR
import HR.Physical
import HR.RoundingBook
import HR.FreeAreaBook
import HR.Limit

/-!
From a seed to the original infinite packing. At the start of physical
stage k the first and second assignments have both been made through k+1.
The two initial calls to plan_next create precisely that boundary.
-/
noncomputable section
namespace HR
open Finset

variable {P : Box} {A E₀ : Multiset Box}

theorem Book.finish_phase {k : ℕ} {U : Multiset Offer} {H : Multiset Hit}
    {S : Multiset Spare} {D C E : Multiset Box}
    (w : Book P A E₀ k (q k) (k+2) U H S D C E) (hs : Seed P A E₀) :
    ∃ C' E', Book P A E₀ k (q (k+1)) (k+2) U H S D C' E' := by
  have aux : ∀ j, q k ≤ j → j ≤ q (k+1) →
      ∃ C' E', Book P A E₀ k j (k+2) U H S D C' E' := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨C,E,w⟩
    | succ j hj ih =>
      intro ht
      obtain ⟨_,_,h⟩ := ih (Nat.le_of_succ_le ht)
      exact h.bin_step hs (phase_mem_iff.mpr ⟨hj,ht⟩)
  exact aux _ (q_strictMono.monotone (Nat.le_succ _)) le_rfl

theorem Seed.frontier (hs : Seed P A E₀) (k : ℕ) :
    ∃ U H S D C E, Book P A E₀ k (q k) (k+2) U H S D C E := by
  induction k with
  | zero =>
    obtain ⟨C,w⟩ := book_start hs
    obtain ⟨_,_,_,w₁⟩ := w.plan_next hs le_rfl (Or.inl rfl)
    obtain ⟨U,H,S,w₂⟩ := w₁.plan_next hs le_rfl (Or.inl rfl)
    exact ⟨U,H,S,0,C,E₀,w₂⟩
  | succ k ih =>
    obtain ⟨U,H,S,D,_,_,w⟩ := ih
    obtain ⟨C,E,h⟩ := w.finish_phase hs
    obtain ⟨D',h'⟩ := h.end_batch
    obtain ⟨U',H',S',h''⟩ := h'.plan_next hs (q_ge_J₀ _) (Or.inr ⟨by omega,le_rfl⟩)
    exact ⟨U',H',S',D',C,0,h''⟩

theorem Seed.finite (hs : Seed P A E₀) (n : ℕ) :
    ∃ R : Multiset Box, Packed sq R ∧ ∀ a < n, tile (a+1) ∈ R := by
  let k := (range n).sup (fun a => tbin (a+1)) + 1
  obtain ⟨U,H,S,D,C,E,w⟩ := hs.frontier k
  refine ⟨_,w.fit.move.single,?_⟩
  intro a ha
  have hm : tbin (a+1) < k := Nat.lt_succ_of_le
    (le_sup (f := fun b => tbin (b+1)) (mem_range.mpr ha))
  have hq : k ≤ q k := q_strictMono.id_le k
  have hplayed : a+1 ∈ played (q k) H S := w.plan.played_complete
    (Nat.succ_pos _) (Or.inr (hm.trans_le hq)) (q_strictMono.monotone (by omega))
  unfold floorPlan
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
    (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hplayed))))))

theorem Seed.extend (hs : Seed P A E₀) : HarmonicPacking.UnitSquareQuestion :=
  of_arbitrary_packed hs.finite

#print axioms Seed.extend
end HR

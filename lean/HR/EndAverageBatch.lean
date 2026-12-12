import HR.EndAverageBatchRounding
import HR.SplitError
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

open scoped BigOperators

noncomputable section
namespace HR

private def endBatchOccurrences (n : ℕ) : Multiset (Fin n) :=
  (List.ofFn (id : Fin n → Fin n) : List (Fin n))

private theorem endBatch_occurrences_map {α : Type*} (A : Multiset α) :
    (endBatchOccurrences A.toList.length).map A.toList.get = A := by
  rw [endBatchOccurrences, Multiset.map_coe, List.map_ofFn]
  change ((List.ofFn A.toList.get : List α) : Multiset α) = A
  rw [List.ofFn_get, Multiset.coe_toList]

private theorem endBatch_sum_occurrences {α : Type*} (A : Multiset α) (f : α → ℝ) :
    (∑ j : Fin A.toList.length, f (A.toList.get j)) = (A.map f).sum := by
  rw [← List.sum_ofFn]
  have h : List.ofFn (fun j : Fin A.toList.length => f (A.toList.get j)) = A.toList.map f :=
    List.ofFn_getElem_eq_map A.toList f
  rw [h, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

private theorem endBatch_sum_positions {n : ℕ} (f : Fin n → ℝ) :
    ((endBatchOccurrences n).map f).sum = ∑ j : Fin n, f j := by
  rw [endBatchOccurrences, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn]
  exact List.sum_ofFn

private theorem endBatch_flatten_sum {α β : Type*} (A : Multiset α)
    (f : α → Multiset β) (g : β → ℝ) :
    ((A.bind f).map g).sum = (A.map fun a => ((f a).map g).sum).sum := by
  change (((A.map f).sum).map g).sum = _
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih]

private theorem split_batch_of_errors (i : ℕ) (E : Multiset Box)
    (he : ∀ e ∈ E, Root i e)
    (hWidth : ∀ l : ℕ, J ≤ l →
      (8 * 16 * 20 * min (qTop i) (b l / 0.12)) / L l ≤ widthErr i)
    (hHeight : ∀ F : Finset ℕ, (∀ j ∈ F, q i ≤ j) →
      (∑ j ∈ F, 8 * (2.55 + 1.90) * b j) ≤ heightErr i)
    (hErr : 0 ≤ splitErr i) :
    ∃ S : Multiset Box, Part E S ∧ (∀ r ∈ S, Row r ∧ r.h ≤ 0.88 * qTop i) ∧
      ∀ l : ℕ, J ≤ l → load l S + debts l S ≤ potentials l E + splitErr i := by
  classical
  by_cases hE : E = 0
  · subst E
    refine ⟨0, Part.refl 0, by simp, ?_⟩
    intro l _
    simpa [debts, potentials] using hErr
  · obtain ⟨hpart, hstrips⟩ := endBatch_part_strips he
    let Tₛ := endBatchStrips E
    let I := Fin Tₛ.toList.length
    let idx := endBatchOccurrences Tₛ.toList.length
    let r : I → Box := Tₛ.toList.get
    have hr (a : I) : EndBatchStrip i (r a) :=
      hstrips _ (Multiset.mem_toList.mp (List.get_mem _ _))
    obtain ⟨cut, hc, hround⟩ := endBatch_round_strips i r hr hWidth hHeight
    let rows (a : I) := endBatchRows (r a) (cut a)
    let S := idx.bind rows
    have hIcc (a : I) : cut a ∈ Set.Icc (0.12 : ℝ) 0.88 := Set.Ioo_subset_Icc_self (hc a)
    have hgeom : Part Tₛ S := by
      have h := Part.each idx r rows (fun a _ => endBatch_part_rows (hr a) (hIcc a))
      rw [show idx.map r = Tₛ from endBatch_occurrences_map Tₛ] at h
      exact h
    refine ⟨S, hpart.trans hgeom, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, _, ha⟩ := Multiset.mem_bind.mp hu
      change u ∈ endBatchRows (r a) (cut a) at ha
      simp only [endBatchRows, Multiset.mem_add, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact endBatch_left_row (hr a) (hIcc a)
      · exact endBatch_left_row (hr a) (endBatch_reflect_mem (hIcc a))
    · intro l hl
      have hcost : load l S + debts l S = ∑ a : I, (load l (rows a) + debts l (rows a)) := by
        unfold S load debts
        rw [endBatch_flatten_sum, endBatch_flatten_sum, Finset.sum_add_distrib,
          endBatch_sum_positions, endBatch_sum_positions]
      calc
        _ = ∑ a : I, (load l (rows a) + debts l (rows a)) := hcost
        _ ≤ ∑ a : I, (endBatchPairCharge l (r a) (cut a) + endBatchSurcharge l (r a)) :=
          Finset.sum_le_sum (fun a _ => endBatch_rows_cost_le hl (hr a) (hIcc a))
        _ ≤ (∑ a : I, (endBatchMean l (r a) + endBatchSurcharge l (r a))) + splitErr i := by
          simp only [Finset.sum_add_distrib]
          linarith only [hround l hl]
        _ = (Tₛ.map (fun z => endBatchMean l z + endBatchSurcharge l z)).sum + splitErr i := by
          rw [endBatch_sum_occurrences Tₛ (fun z => endBatchMean l z + endBatchSurcharge l z)]
        _ ≤ _ := add_le_add (endBatch_mean_strips_le he hl) le_rfl

/-- Simultaneously split all end pieces of one physical phase, preserving their
packing and paying the actual row load and debt in every window. -/
theorem split_batch (i : ℕ) (E : Multiset Box) (he : ∀ e ∈ E, Root i e) :
    ∃ S : Multiset Box, Part E S ∧ (∀ r ∈ S, Row r ∧ r.h ≤ 0.88 * qTop i) ∧
      (∀ l : ℕ, J ≤ l → load l S + debts l S ≤ potentials l E + splitErr i) :=
  split_batch_of_errors i E he (widthErr_bound i) (heightErr_bound i) (splitErr_nonneg i)

end HR
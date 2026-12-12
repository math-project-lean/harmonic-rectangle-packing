import HR.Offers
import HR.SpectrumSlots
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! Slot multiplicities and the pressure estimate from the row load. -/

noncomputable section

open Finset

namespace HR

private theorem slots_cons (r : Box) (A : Multiset Box) :
    slots (r ::ₘ A) = Multiset.replicate (quota r) r + slots A := by
  simp [slots]

theorem slots_add (A B : Multiset Box) : slots (A + B) = slots A + slots B := by
  simp [slots]

theorem slots_mono {A B : Multiset Box} (h : A ≤ B) : slots A ≤ slots B := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  exact Multiset.le_iff_exists_add.mpr ⟨slots C, slots_add A C⟩

theorem mem_slots {A : Multiset Box} {r : Box} (h : r ∈ slots A) : r ∈ A := by
  induction A using Multiset.induction_on with
  | empty => simp [slots] at h
  | cons a A ih =>
    rw [slots_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact Multiset.mem_cons.mpr (.inl (Multiset.eq_of_mem_replicate h))
    · exact Multiset.mem_cons_of_mem (ih h)

theorem slots_filter (A : Multiset Box) (p : Box → Prop) [DecidablePred p] :
    slots (A.filter p) = (slots A).filter p := by
  induction A using Multiset.induction_on with
  | empty => simp [slots]
  | cons r A ih =>
    rw [slots_cons, Multiset.filter_add]
    by_cases hp : p r
    · have hrep : (Multiset.replicate (quota r) r).filter p =
          Multiset.replicate (quota r) r :=
        Multiset.filter_eq_self.mpr fun s hs => (Multiset.eq_of_mem_replicate hs).symm ▸ hp
      rw [Multiset.filter_cons_of_pos A hp, slots_cons, ih, hrep]
    · have hrep : (Multiset.replicate (quota r) r).filter p = 0 :=
        Multiset.filter_eq_nil.mpr fun s hs => (Multiset.eq_of_mem_replicate hs).symm ▸ hp
      rw [Multiset.filter_cons_of_neg A hp, ih, hrep, zero_add]

private theorem sum_slots (A : Multiset Box) (f : Box → ℝ) :
    ((slots A).map f).sum = (A.map fun r => (quota r : ℝ) * f r).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [slots]
  | cons r A ih =>
    rw [slots_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem sum_map_mono_of_nonneg {A B : Multiset Box} (h : A ≤ B)
    (f : Box → ℝ) (hf : ∀ r ∈ B, 0 ≤ f r) : (A.map f).sum ≤ (B.map f).sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.sum_add]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro v hv
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hv
  exact hf r (Multiset.mem_add.mpr (.inr hr))

private def slotPressure (n : ℕ) (r : Box) : ℝ :=
  if n ∈ slotSet r then 1 / ((slotSet r).card : ℝ) else 0

theorem pressure_mono {A B : Multiset Box} (h : A ≤ B) (n : ℕ) :
    pressure A n ≤ pressure B n :=
  sum_map_mono_of_nonneg h (slotPressure n) fun r _ => by
    unfold slotPressure
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl

private theorem row_weight_nonneg (l : ℕ) {r : Box} (hr : Row r) : 0 ≤ weight l r := by
  unfold weight
  split
  · have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
    positivity
  · exact le_rfl

theorem load_mono {A B : Multiset Box} (h : A ≤ B) (hr : ∀ r ∈ B, Row r) (l : ℕ) :
    load l A ≤ load l B :=
  sum_map_mono_of_nonneg h (weight l) fun r hm => row_weight_nonneg l (hr r hm)

private theorem slotSet_eligible {r : Box} {n : ℕ} (hr : Row r) (hn : n ∈ slotSet r) :
    M ≤ n ∧ eligible (bin r.h) (tbin n) := by
  obtain ⟨k, hk, hel, hlabel⟩ := (mem_choices_iff hr.index).mp hn
  obtain ⟨hM, hin⟩ := (mem_labels_iff hk).mp hlabel
  refine ⟨hM, ?_⟩
  rw [tbin, hin.index]
  exact hel

private theorem slotSet_bin_mem_window {r : Box} {n : ℕ} (hr : Row r)
    (hn : n ∈ slotSet r) : bin r.h ∈ window (max J (tbin n - 19)) := by
  obtain ⟨hlo, hhi⟩ := (slotSet_eligible hr hn).2
  rw [window, mem_Ico]
  refine ⟨max_le hr.index (by omega), ?_⟩
  have hleft := le_max_right J (tbin n - 19)
  omega

/-- All rows that can request a given tail label are covered by a single load window. -/
theorem pressure_bound {R : Multiset Box} (hr : ∀ r ∈ R, Row r)
    (hf : ∀ l : ℕ, J ≤ l → load l R ≤ 0.98) (n : ℕ) :
    pressure (slots R) n ≤ 0.98 := by
  change ((slots R).map (slotPressure n)).sum ≤ _
  rw [sum_slots]
  by_cases hn : M ≤ n
  · let l := max J (tbin n - 19)
    calc
      _ ≤ load l R := Multiset.sum_map_le_sum_map _ _ fun r hm => by
        have hrow := hr r hm
        by_cases hslot : n ∈ slotSet r
        · have hwin : bin r.h ∈ window l := slotSet_bin_mem_window hrow hslot
          rw [slotPressure, ite_eq_left hslot, weight, ite_eq_left hwin, ← mul_div_assoc, mul_one]
          exact quota_div_choices_le hrow
        · simpa only [slotPressure, ite_eq_right hslot, mul_zero] using row_weight_nonneg l hrow
      _ ≤ 0.98 := hf l (le_max_left _ _)
  · have hz : (R.map fun r => (quota r : ℝ) * slotPressure n r) = R.map (fun _ => (0 : ℝ)) :=
      Multiset.map_congr rfl fun r hm => by
        have hslot : n ∉ slotSet r := fun h => hn (slotSet_eligible (hr r hm) h).1
        simp only [slotPressure, ite_eq_right hslot, mul_zero]
    norm_num [hz]

end HR


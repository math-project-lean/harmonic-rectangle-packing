import HR.History
import HR.SpectrumSlotsGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
Fill the ordinary and split rows with their assigned tile occurrences.
Each row produces its own positive, oriented end and the prescribed gaps.
-/

noncomputable section

namespace HR

private theorem row_quota_le {r : Box} (hr : Row r) : (quota r : ℝ) * r.h ≤ r.w := by
  apply (le_div_iff₀ hr.1).1
  exact Nat.floor_le (div_nonneg (hr.1.le.trans hr.2.1) hr.1.le)

private theorem row_quota_pos {r : Box} (hr : Row r) : 0 < quota r :=
  (Nat.one_le_floor_iff _).2 ((le_div_iff₀ hr.1).2 (by simpa using hr.2.1))

private theorem row_slot_bounds {r : Box} (hr : Row r) {n : ℕ} (hn : n ∈ slotSet r) :
    (tile n).w < r.h ∧ (tile n).h ≤ r.h ∧
      b (bin r.h + 20) ≤ (tile n).w ∧
      (1 - 60 / (bin r.h : ℝ)) * r.h ≤ (tile n).w := by
  have hj := hr.index
  obtain ⟨k, hk, hjk, hlabel⟩ := (mem_choices_iff hj).1 hn
  have hgeo := eligible_tile_bounds ((show J₀ ≤ J by decide).trans hj) hk hr.height hjk hlabel
  obtain ⟨hM, hy⟩ := (mem_labels_iff hk).1 hlabel
  have hnp : 0 < (n : ℝ) := by exact_mod_cast M_pos.trans_le hM
  have hyw : (tile n).h ≤ (tile n).w := by
    unfold tile
    exact div_le_div_of_nonneg_left (by norm_num) hnp (by linarith)
  have hnext : k + 1 ≤ bin r.h + 20 := Nat.succ_le_succ hjk.2
  have hlower := (b_anti (Nat.succ_pos k) hnext).trans hy.1.le
  have hratio := (div_le_iff₀ hr.1).1 hgeo.ratio_le
  change r.h - (tile n).h ≤ 60 / (bin r.h : ℝ) * r.h at hratio
  exact ⟨hgeo.width_lt_height, hyw.trans hgeo.width_lt_height.le,
    hlower.trans hyw, by linarith only [hratio, hyw]⟩

private theorem row_ratio_nonneg (r : Box) : 0 ≤ 60 / (bin r.h : ℝ) :=
  div_nonneg (by norm_num) (Nat.cast_nonneg _)

private theorem approved_end {r : Box} (hr : Row r) {w : ℝ} (hw : 0 < w)
    (hlimit : w ≤ endLimit r) (hwidth : w ≤ remWidth r + (60 / (bin r.h : ℝ)) * r.w) :
    ApprovedEnd r (⟨w, r.h⟩ : Box).sorted := by
  have hrw := hr.1.trans_le hr.2.1
  have hrem : 0 ≤ remWidth r := sub_nonneg.mpr (row_quota_le hr)
  have hrem_lt : remWidth r < r.h := by
    have hfloor : r.w / r.h < (quota r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h := (div_lt_iff₀ hr.1).1 hfloor
    unfold remWidth
    linarith only [h]
  have hJ : (J : ℝ) ≤ (bin r.h : ℝ) := by exact_mod_cast hr.index
  have hη : 60 / (bin r.h : ℝ) ≤ 0.00135 := calc
    _ ≤ 60 / (J : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num [J]) hJ
    _ ≤ _ := by norm_num [J]
  have habs : max w r.h ≤ r.h + (60 / (bin r.h : ℝ)) * r.w := by
    apply max_le_iff.mpr
    exact ⟨hwidth.trans (add_le_add hrem_lt.le le_rfl),
      le_add_of_nonneg_right (mul_nonneg (row_ratio_nonneg r) hrw.le)⟩
  have hlong : max w r.h ≤ r.h + 0.00135 * r.w :=
    habs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hη hrw.le))
  have hshort : min w r.h ≤ remWidth r + 0.00135 * r.w :=
    (min_le_left _ _).trans (hwidth.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hη hrw.le)))
  refine ⟨lt_min hw hr.1, (min_le_right _ _).trans (le_max_right _ _), min_le_right _ _,
    ?_, ?_, habs, ?_⟩
  · exact max_le_iff.mpr ⟨hlimit.trans (le_max_right _ _), le_max_left _ _⟩
  · exact le_min (min_le_right _ _) ((min_le_left _ _).trans hlimit)
  · intro l
    by_cases he : x l ≤ (⟨w, r.h⟩ : Box).sorted.h
    · have hr' : x l ≤ r.h := he.trans (min_le_right _ _)
      rw [pot, debt, ite_eq_left he, ite_eq_left hr']
      change 2.55 * max w r.h + 1.90 * min w r.h ≤ _
      linarith only [hlong, hshort]
    · rw [pot, ite_eq_right he]
      unfold debt
      split_ifs
      · have hpos := hr.1
        positivity
      · exact le_rfl

private theorem fill_row {r : Box} (hr : Row r) (H : Multiset Hit)
    (hs : H.map Prod.fst = Multiset.replicate (quota r) r)
    (hv : ∀ a ∈ H, a.2 ∈ slotSet a.1) :
    ∃ e, Part {r} ((H.map Prod.snd).map tile + H.map hitsGap + {e}) ∧ ApprovedEnd r e := by
  let N := H.map Prod.snd
  let S := (N.map fun n => (tile n).w).sum
  have hfirst (a : Hit) (ha : a ∈ H) : a.1 = r := by
    apply Multiset.eq_of_mem_replicate (n := quota r)
    rw [← hs]
    exact Multiset.mem_map.mpr ⟨a, ha, rfl⟩
  have hcard : N.card = quota r := by
    simpa [N] using congrArg Multiset.card hs
  have hN : N ≠ 0 := Multiset.card_pos.mp (hcard.symm ▸ row_quota_pos hr)
  have hslot (n : ℕ) (hn : n ∈ N) : n ∈ slotSet r := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hn
    simpa only [hfirst a ha] using hv a ha
  have hq := row_quota_le hr
  have hfit : S < r.w := calc
    S < (N.map fun _ => r.h).sum :=
      Multiset.sum_lt_sum_of_nonempty (by simpa using hN)
        (fun n hn => (row_slot_bounds hr (hslot n hn)).1)
    _ = (quota r : ℝ) * r.h := by simp [hcard, nsmul_eq_mul]
    _ ≤ r.w := hq
  have hlow : (quota r : ℝ) * b (bin r.h + 20) ≤ S := calc
    _ = (N.map fun _ => b (bin r.h + 20)).sum := by simp [hcard, nsmul_eq_mul]
    _ ≤ S := Multiset.sum_map_le_sum_map _ _
      (fun n hn => (row_slot_bounds hr (hslot n hn)).2.2.1)
  let ρ : ℝ := 60 / (bin r.h : ℝ)
  have hwidth : r.w - S ≤ remWidth r + ρ * r.w := by
    have hlo : (quota r : ℝ) * r.h - ρ * r.w ≤ S := calc
      _ ≤ (quota r : ℝ) * r.h - ρ * ((quota r : ℝ) * r.h) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hq (row_ratio_nonneg r)) _
      _ = (quota r : ℝ) * ((1 - ρ) * r.h) := by ring
      _ = (N.map fun _ => (1 - ρ) * r.h).sum := by simp [hcard, nsmul_eq_mul]
      _ ≤ S := Multiset.sum_map_le_sum_map _ _
        (fun n hn => (row_slot_bounds hr (hslot n hn)).2.2.2)
    unfold remWidth
    linarith only [hlo]
  have hgood : ∀ t ∈ N.map tile, t.good ∧ t.h ≤ r.h := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp ht
    exact ⟨tile_good n, (row_slot_bounds hr (hslot n hn)).2.1⟩
  have hsum : ((N.map tile).map Box.w).sum = S := by
    simp only [S, Multiset.map_map, Function.comp_def]
  have hgaps :
      (N.map tile).map (fun t => (⟨t.w, r.h - t.h⟩ : Box)) = H.map hitsGap := by
    simp only [N, Multiset.map_map, Function.comp_def]
    apply Multiset.map_congr rfl
    intro a ha
    simp [hitsGap, above, hfirst a ha]
  let e : Box := ⟨r.w - S, r.h⟩
  have hpart : Part {r} (N.map tile + H.map hitsGap + {e}) := by
    have h := Part.shelf (N.map tile) hgood (hsum.symm ▸ hfit.le)
    rw [hgaps, hsum, show (⟨r.w, r.h⟩ : Box) = r from rfl] at h
    exact h
  exact ⟨e.sorted, hpart.trans ((Part.sort e).extraLeft _),
    approved_end hr (sub_pos.mpr hfit) (sub_le_sub_left hlow _) hwidth⟩

theorem fill_rows (R : Multiset Box) (H : Multiset Hit) (hr : ∀ r ∈ R, Row r)
    (hs : H.map Prod.fst = slots R) (hv : ∀ h ∈ H, h.2 ∈ slotSet h.1) :
    ∃ E : Multiset Box, Part R ((H.map Prod.snd).map tile + H.map hitsGap + E) ∧
      Multiset.Rel ApprovedEnd R E := by
  induction R using Multiset.induction_on generalizing H with
  | empty =>
    have hcard : H.card = 0 := by simpa [slots] using congrArg Multiset.card hs
    have hH : H = 0 := by simpa using hcard
    subst H
    exact ⟨0, by simpa using Part.refl (0 : Multiset Box), Multiset.Rel.zero⟩
  | cons r R ih =>
    have hslots : slots (r ::ₘ R) = Multiset.replicate (quota r) r + slots R := by
      simp [slots]
    have hrel : Multiset.Rel (fun (r : Box) (a : Hit) => r = a.1)
        (Multiset.replicate (quota r) r + slots R) H :=
      (Multiset.rel_map_right (f := Prod.fst)).mp (Multiset.rel_eq.mpr (hs.trans hslots).symm)
    obtain ⟨A, B, hA, hB, rfl⟩ := Multiset.rel_add_left.mp hrel
    have hsA : A.map Prod.fst = Multiset.replicate (quota r) r :=
      (Multiset.rel_eq.mp ((Multiset.rel_map_right (f := Prod.fst)).mpr hA)).symm
    have hsB : B.map Prod.fst = slots R :=
      (Multiset.rel_eq.mp ((Multiset.rel_map_right (f := Prod.fst)).mpr hB)).symm
    obtain ⟨e, hp, he⟩ := fill_row (hr r (by simp)) A hsA
      (fun a ha => hv a (Multiset.mem_add.mpr (Or.inl ha)))
    obtain ⟨E, hP, hE⟩ := ih B (fun a ha => hr a (Multiset.mem_cons_of_mem ha)) hsB
      (fun a ha => hv a (Multiset.mem_add.mpr (Or.inr ha)))
    refine ⟨e ::ₘ E, ?_, hE.cons he⟩
    rw [← Multiset.singleton_add r]
    apply (hp.parallel hP).trans
    apply Part.congr
    simp only [Multiset.map_add, ← Multiset.singleton_add]
    ac_rfl

end HR

import HR.Offers
import HR.RoundingApplications
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

open scoped BigOperators
open Finset

noncomputable section

namespace HR

-- Use a finite index for every multiset occurrence, including repeated offers.
private def occurrence {K : Type} (A : Multiset K) (i : Fin A.toList.length) : K :=
  A.toList.get i

private theorem occurrence_mem {K : Type} (A : Multiset K) (i : Fin A.toList.length) :
    occurrence A i ∈ A :=
  Multiset.mem_toList.mp (List.get_mem _ _)

private theorem sum_occurrences {K M : Type} [AddCommMonoid M]
    (A : Multiset K) (f : K → M) :
    (∑ i : Fin A.toList.length, f (occurrence A i)) = (A.map f).sum := by
  rw [← List.sum_ofFn]
  have h : List.ofFn (fun i : Fin A.toList.length => f (occurrence A i)) = A.toList.map f := by
    exact List.ofFn_getElem_eq_map A.toList f
  rw [h, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

private theorem sum_map_singletons {K V : Type} (A : Multiset K) (f : K → V) :
    (A.map fun a => ({f a} : Multiset V)).sum = A.map f := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih]

private theorem sum_map_indicator {K V : Type} [DecidableEq V]
    (A : Multiset K) (f : K → V) (a : V) :
    (A.map fun k => if f k = a then (1 : ℕ) else 0).sum = (A.map f).count a := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons k A ih =>
    by_cases h : f k = a <;> simp [h, Ne.symm, ih, Nat.add_comm]

private def collect {U V : Type} [Fintype U] (f : U → V) : Multiset V :=
  (univ : Finset U).val.map f

private theorem collect_as_sum {U V : Type} [Fintype U] (f : U → V) :
    collect f = ∑ u, ({f u} : Multiset V) := by
  rw [sum_eq_multiset_sum, sum_map_singletons]
  rfl

private theorem collect_occurrences {K V : Type} (A : Multiset K) (f : K → V) :
    collect (fun i : Fin A.toList.length => f (occurrence A i)) = A.map f := by
  rw [collect_as_sum, sum_occurrences A (fun a => ({f a} : Multiset V)), sum_map_singletons]

private theorem collect_map {U V W : Type} [Fintype U] (f : U → V) (g : V → W) :
    (collect f).map g = collect (fun u => g (f u)) := by
  rw [collect, Multiset.map_map]
  rfl

private theorem collect_sum {U V W : Type} [Fintype U] [Fintype V] (f : U ⊕ V → W) :
    collect f = collect (fun u => f (.inl u)) + collect (fun v => f (.inr v)) := by
  simp only [collect_as_sum, Fintype.sum_sum_type]

private theorem sum_collect {U M : Type} [Fintype U] [AddCommMonoid M] (f : U → M) :
    (collect f).sum = ∑ u, f u :=
  (sum_eq_multiset_sum _ _).symm

private theorem collect_equiv_labels {U : Type} [Fintype U] {N : Finset ℕ}
    (e : U ≃ ↥N) :
    collect (fun u => (e u).val) = N.val := by
  calc
    _ = ∑ u, ({(e u).val} : Multiset ℕ) := collect_as_sum _
    _ = ∑ n : ↥N, ({n.val} : Multiset ℕ) := e.sum_comp (fun n : ↥N => ({n.val} : Multiset ℕ))
    _ = ∑ n ∈ N, ({n} : Multiset ℕ) := sum_coe_sort N _
    _ = _ := sum_multiset_singleton N

private abbrev OfferSlot (A : Multiset Offer) := Fin A.toList.length

private abbrev StoreSlot (G : Finset Pool) (A : Multiset Offer) :=
  Σ g : ↥G, Fin (g.val.card - (A.map Prod.snd).count g.val)

private def slotPool (G : Finset Pool) (A : Multiset Offer)
    (ha : ∀ a ∈ A, a.2 ∈ G) : OfferSlot A ⊕ StoreSlot G A → ↥G
  | .inl i => ⟨(occurrence A i).2, ha _ (occurrence_mem A i)⟩
  | .inr j => j.1

-- The unused positions make the slot count equal to the number of labels in each pool.
private theorem slotPool_card (G : Finset Pool) (A : Multiset Offer)
    (ha : ∀ a ∈ A, a.2 ∈ G)
    (hcnt : ∀ g ∈ G, (A.map Prod.snd).count g ≤ g.card) (g : ↥G) :
    (univ.filter fun x => slotPool G A ha x = g).card = g.val.card := by
  classical
  rw [card_filter, Fintype.sum_sum_type]
  have hleft :
      (∑ i : OfferSlot A, if slotPool G A ha (.inl i) = g then (1 : ℕ) else 0) =
        (A.map Prod.snd).count g.val := by
    calc
      _ = ∑ i : OfferSlot A, if (occurrence A i).2 = g.val then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        simp only [Subtype.ext_iff, slotPool]
      _ = _ := (sum_occurrences A _).trans (sum_map_indicator A Prod.snd g.val)
  rw [hleft, Fintype.sum_sigma]
  have hright :
      (∑ a : ↥G, ∑ j : Fin (a.val.card - (A.map Prod.snd).count a.val),
        if slotPool G A ha (.inr ⟨a, j⟩) = g then (1 : ℕ) else 0) =
        g.val.card - (A.map Prod.snd).count g.val := by
    calc
      _ = ∑ a : ↥G, if a = g then a.val.card - (A.map Prod.snd).count a.val else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases h : a = g <;> simp [slotPool, h]
      _ = _ := by simp
  rw [hright]
  exact Nat.add_sub_of_le (hcnt _ g.property)

private theorem label_mem_pool {G : Finset Pool} {N : Finset ℕ}
    (hN : G.biUnion id = N) (y : ↥N) :
    ∃ g : ↥G, y.val ∈ g.val := by
  have hmem : y.val ∈ G.biUnion id := hN.symm ▸ y.property
  obtain ⟨g, hg, hy⟩ := mem_biUnion.mp hmem
  exact ⟨⟨g, hg⟩, hy⟩

private def labelPool {G : Finset Pool} {N : Finset ℕ} (hN : G.biUnion id = N)
    (y : ↥N) : ↥G :=
  Classical.choose (label_mem_pool hN y)

private theorem labelPool_iff {G : Finset Pool} {N : Finset ℕ} (hN : G.biUnion id = N)
    (hdis : (G : Set Pool).PairwiseDisjoint id) (y : ↥N) (g : ↥G) :
    labelPool hN y = g ↔ y.val ∈ g.val := by
  have hy : y.val ∈ (labelPool hN y).val := Classical.choose_spec (label_mem_pool hN y)
  constructor
  · intro h
    rwa [h] at hy
  · intro hg
    apply Subtype.ext
    by_contra hne
    exact (disjoint_left.mp (hdis (labelPool hN y).property g.property hne) hy) hg

private theorem labelPool_sum {G : Finset Pool} {N : Finset ℕ} (hN : G.biUnion id = N)
    (hdis : (G : Set Pool).PairwiseDisjoint id) (g : ↥G)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ y ∈ univ.filter (fun y => labelPool hN y = g), f y.val) = ∑ n ∈ g.val, f n := by
  have hsub : g.val ⊆ N := fun n hn => by
    rw [← hN]
    exact mem_biUnion.mpr ⟨g.val, g.property, hn⟩
  calc
    _ = ∑ y : ↥N, if y.val ∈ g.val then f y.val else 0 := by
      rw [sum_filter]
      simp only [labelPool_iff hN hdis]
    _ = _ := by
      rw [sum_coe_sort N (fun n => if n ∈ g.val then f n else 0),
        ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]

private theorem labelPool_card {G : Finset Pool} {N : Finset ℕ} (hN : G.biUnion id = N)
    (hdis : (G : Set Pool).PairwiseDisjoint id) (g : ↥G) :
    (univ.filter fun y => labelPool hN y = g).card = g.val.card := by
  simpa using labelPool_sum hN hdis g (fun _ => (1 : ℕ))

private theorem tile_width_nonneg (n : ℕ) : 0 ≤ (tile n).w :=
  div_nonneg zero_le_one (Nat.cast_nonneg n)

private theorem gap_nonneg (H : ℝ) (n l : ℕ) : 0 ≤ gapCost H n l := by
  unfold gapCost
  split
  · exact tile_width_nonneg n
  · exact le_rfl

private theorem gap_norm (L : Finset ℕ) (H : ℝ) (n : ℕ) :
    (∑ l : ↥L, |gapCost H n l.val|) ≤ (tile n).w := by
  calc
    _ = ∑ l ∈ L, |gapCost H n l| := sum_coe_sort L (fun l => |gapCost H n l|)
    _ = ∑ l ∈ L, if bin (H - (tile n).h) = l then (tile n).w else 0 := by
      apply sum_congr rfl
      intro l _
      exact abs_of_nonneg (gap_nonneg H n l)
    _ = if bin (H - (tile n).h) ∈ L then (tile n).w else 0 := sum_ite_eq L _ _
    _ ≤ _ := by
      by_cases h : bin (H - (tile n).h) ∈ L <;> simp [h, tile_width_nonneg]

private theorem average_gap_norm (L : Finset ℕ) (n : ℕ) :
    (∑ l : ↥L, |Dcost n l.val|) ≤ (tile n).w := by
  have hnonneg (l : ℕ) : 0 ≤ Dcost n l :=
    div_nonneg (sum_nonneg fun d _ => gap_nonneg (mainHt n d) n l) (by norm_num)
  calc
    _ = ∑ l : ↥L, Dcost n l.val := sum_congr rfl (fun l _ => abs_of_nonneg (hnonneg l.val))
    _ = (∑ d : Fin 16, ∑ l : ↥L, gapCost (mainHt n d) n l.val) / 16 := by
      simp only [Dcost, div_eq_mul_inv, sum_mul]
      exact sum_comm
    _ ≤ (∑ _d : Fin 16, (tile n).w) / 16 :=
      by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply sum_le_sum
        intro d _
        calc
          _ ≤ ∑ l : ↥L, |gapCost (mainHt n d) n l.val| := sum_le_sum fun _ _ => le_abs_self _
          _ ≤ _ := gap_norm L (mainHt n d) n
    _ = _ := by simp

-- Every placement cost has at most one possible nonzero coordinate.
private def offerCoordinate (A : Multiset Offer) (N : Finset ℕ) (p : OfferSlot A × ↥N) : ℕ :=
  bin ((occurrence A p.1).1.h - (tile p.2.val).h)

private def storeCoordinate (N : Finset ℕ) (p : ↥N × Fin 16) : ℕ :=
  bin (mainHt p.1.val p.2 - (tile p.1.val).h)

private def secondCoordinates (A : Multiset Offer) (N : Finset ℕ) : Finset ℕ :=
  univ.image (offerCoordinate A N) ∪ univ.image (storeCoordinate N)

private theorem offer_gap_zero {A : Multiset Offer} {N : Finset ℕ} {l : ℕ}
    (hl : l ∉ secondCoordinates A N) (i : OfferSlot A) (n : ↥N) :
    gapCost (occurrence A i).1.h n.val l = 0 := by
  have hmem : offerCoordinate A N (i, n) ∈ secondCoordinates A N := by
    unfold secondCoordinates
    exact mem_union_left _ (mem_image_of_mem (offerCoordinate A N) (mem_univ (i, n)))
  have hn : offerCoordinate A N (i, n) ≠ l := fun he => hl (he ▸ hmem)
  exact ite_eq_right hn

private theorem store_gap_zero {A : Multiset Offer} {N : Finset ℕ} {l : ℕ}
    (hl : l ∉ secondCoordinates A N) (n : ↥N) (d : Fin 16) :
    gapCost (mainHt n.val d) n.val l = 0 := by
  have hmem : storeCoordinate N (n, d) ∈ secondCoordinates A N := by
    unfold secondCoordinates
    exact mem_union_right _ (mem_image_of_mem (storeCoordinate N) (mem_univ (n, d)))
  have hn : storeCoordinate N (n, d) ≠ l := fun he => hl (he ▸ hmem)
  exact ite_eq_right hn

private theorem average_gap_zero {A : Multiset Offer} {N : Finset ℕ} {l : ℕ}
    (hl : l ∉ secondCoordinates A N) (n : ↥N) : Dcost n.val l = 0 := by
  simp only [Dcost, store_gap_zero hl n, sum_const_zero, zero_div]

private def slotCost (G : Finset Pool) (A : Multiset Offer) (N : Finset ℕ) :
    OfferSlot A ⊕ StoreSlot G A → ↥N → ℕ → ℝ
  | .inl i, n, l => gapCost (occurrence A i).1.h n.val l
  | .inr _, n, l => Dcost n.val l

-- Summing an average once per position recovers the baseline bill, since each
-- group has as many positions as labels.
private theorem sum_group_average {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
    [DecidableEq F] (gx : X → F) (gy : Y → F) (f : Y → ℝ)
    (hc : ∀ a, (univ.filter fun x => gx x = a).card = (univ.filter fun y => gy y = a).card) :
    (∑ x, (∑ y ∈ univ.filter (fun y => gy y = gx x), f y) /
      ((univ.filter fun y => gy y = gx x).card : ℝ)) = ∑ y, f y := by
  let ys (a : F) := univ.filter fun y => gy y = a
  let avg (a : F) := (∑ y ∈ ys a, f y) / ((ys a).card : ℝ)
  change (∑ x, avg (gx x)) = _
  calc
    _ = ∑ a, ∑ x ∈ univ.filter (fun x => gx x = a), avg (gx x) :=
      (sum_fiberwise univ gx (fun x => avg (gx x))).symm
    _ = ∑ a, ∑ y ∈ ys a, f y := by
      apply sum_congr rfl
      intro a _
      have hsum :
          (∑ x ∈ univ.filter (fun x => gx x = a), avg (gx x)) =
            ((univ.filter fun x => gx x = a).card : ℝ) * avg a := by
        calc
          _ = ∑ _x ∈ univ.filter (fun x => gx x = a), avg a := by
            apply sum_congr rfl
            intro x hx
            rw [(mem_filter.mp hx).2]
          _ = _ := by simp
      rw [hsum, hc a]
      change ((ys a).card : ℝ) * ((∑ y ∈ ys a, f y) / ((ys a).card : ℝ)) = _
      by_cases h : (ys a).card = 0
      · simp [card_eq_zero.mp h]
      · rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ (∑ y ∈ ys a, f y)
          (show ((ys a).card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr h)
    _ = _ := sum_fiberwise univ gy f

private theorem second_expected_bill (G : Finset Pool) (A : Multiset Offer) (N : Finset ℕ)
    (hN : G.biUnion id = N) (hdis : (G : Set Pool).PairwiseDisjoint id)
    (ha : ∀ a ∈ A, a.2 ∈ G)
    (heq : ∀ g, (univ.filter fun x => slotPool G A ha x = g).card =
      (univ.filter fun y => labelPool hN y = g).card)
    (l : ℕ) :
    (∑ x, (∑ y ∈ univ.filter (fun y => labelPool hN y = slotPool G A ha x),
      slotCost G A N x y l) /
      ((univ.filter fun y => labelPool hN y = slotPool G A ha x).card : ℝ)) =
      baseBill N l + groupBill A l := by
  let part (x : OfferSlot A ⊕ StoreSlot G A) :=
    univ.filter fun y => labelPool hN y = slotPool G A ha x
  let base (x : OfferSlot A ⊕ StoreSlot G A) :=
    (∑ y ∈ part x, Dcost y.val l) / ((part x).card : ℝ)
  let delta : OfferSlot A ⊕ StoreSlot G A → ℝ :=
    Sum.elim (fun i => meanDelta (occurrence A i) l) (fun _ => 0)
  have hlocal (x : OfferSlot A ⊕ StoreSlot G A) :
      (∑ y ∈ part x, slotCost G A N x y l) / ((part x).card : ℝ) = base x + delta x := by
    cases x with
    | inl i =>
      let a := occurrence A i
      let g := slotPool G A ha (.inl i)
      change (∑ y ∈ univ.filter (fun y => labelPool hN y = g), gapCost a.1.h y.val l) /
          ((univ.filter (fun y => labelPool hN y = g)).card : ℝ) =
        (∑ y ∈ univ.filter (fun y => labelPool hN y = g), Dcost y.val l) /
          ((univ.filter (fun y => labelPool hN y = g)).card : ℝ) + meanDelta a l
      rw [labelPool_sum hN hdis g (fun n => gapCost a.1.h n l),
        labelPool_sum hN hdis g (fun n => Dcost n l), labelPool_card hN hdis g]
      change (∑ n ∈ a.2, gapCost a.1.h n l) / (a.2.card : ℝ) =
        (∑ n ∈ a.2, Dcost n l) / (a.2.card : ℝ) + meanDelta a l
      rw [meanDelta, ← add_div, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro n _
      ring
    | inr j => simp [base, delta, slotCost]
  change (∑ x, (∑ y ∈ part x, slotCost G A N x y l) / ((part x).card : ℝ)) = _
  calc
    _ = ∑ x, (base x + delta x) := sum_congr rfl fun x _ => hlocal x
    _ = (∑ x, base x) + ∑ x, delta x := sum_add_distrib
    _ = _ := by
      have hb : (∑ x, base x) = baseBill N l :=
        (sum_group_average (slotPool G A ha) (labelPool hN) (fun y => Dcost y.val l) heq).trans
          (sum_coe_sort N (fun n => Dcost n l))
      have hd : (∑ x, delta x) = groupBill A l := by
        rw [Fintype.sum_sum_type]
        change ((∑ i : OfferSlot A, meanDelta (occurrence A i) l) + ∑ _j : StoreSlot G A, (0 : ℝ)) = _
        rw [sum_const_zero, add_zero, sum_occurrences A (fun a => meanDelta a l)]
        rfl
      rw [hb, hd]

/-- Assign every requested row occurrence a distinct eligible tile, then round
the unused tiles' main-store heights. The two discrepancies are `44 * t`
for the permutation and `2 * t` for the main-store heights. -/
theorem round_second (G : Finset Pool) (A : Multiset Offer) (N : Finset ℕ) (t : ℝ)
    (ht : 0 < t) (hN : G.biUnion id = N) (hdis : (G : Set Pool).PairwiseDisjoint id)
    (hcard : ∀ g ∈ G, 0 < g.card ∧ g.card ≤ 2048)
    (hw : ∀ n ∈ N, (tile n).w ≤ t)
    (ha : ∀ a ∈ A, a.2 ∈ G ∧ ∀ n ∈ a.2, n ∈ choices (bin a.1.h))
    (hcnt : ∀ g ∈ G, (A.map Prod.snd).count g ≤ g.card) :
    ∃ (H : Multiset Hit) (S : Multiset Spare),
      H.map Prod.fst = A.map Prod.fst ∧ H.map Prod.snd + S.map Prod.fst = N.val ∧
      (∀ a ∈ H, a.2 ∈ choices (bin a.1.h)) ∧
      ∀ l : ℕ, |hitBill H l + spareBill S l - (baseBill N l + groupBill A l)| ≤ 46 * t := by
  classical
  have haPool : ∀ a ∈ A, a.2 ∈ G := fun a hm => (ha a hm).1
  let gx := slotPool G A haPool
  let gy := labelPool hN
  let L := secondCoordinates A N
  have heq (g : ↥G) :
      (univ.filter fun x => gx x = g).card = (univ.filter fun y => gy y = g).card :=
    (slotPool_card G A haPool hcnt g).trans (labelPool_card hN hdis g).symm
  have hsize (g : ↥G) : (univ.filter fun y => gy y = g).card ≤ 2048 := by
    exact (labelPool_card hN hdis g).trans_le (hcard _ g.property).2
  have hcolumn (x : OfferSlot A ⊕ StoreSlot G A) (y : ↥N) :
      (∑ l : ↥L, |slotCost G A N x y l.val|) ≤ t := by
    cases x with
    | inl i => exact (gap_norm L (occurrence A i).1.h y.val).trans (hw _ y.property)
    | inr j => exact (average_gap_norm L y.val).trans (hw _ y.property)
  obtain ⟨e, hg, hperm⟩ :=
    round_permutation gx gy (fun x y (l : ↥L) => slotCost G A N x y l.val) t ht.le heq hsize hcolumn
  have hperm_bill (l : ℕ) :
      |(∑ x, slotCost G A N x (e x) l) - (baseBill N l + groupBill A l)| ≤ 44 * t := by
    rw [← second_expected_bill G A N hN hdis haPool heq l]
    by_cases hl : l ∈ L
    · exact hperm ⟨l, hl⟩
    · have hz (x : OfferSlot A ⊕ StoreSlot G A) (y : ↥N) : slotCost G A N x y l = 0 := by
        cases x with
        | inl i => exact offer_gap_zero hl i y
        | inr j => exact average_gap_zero hl y
      simp only [hz, sum_const_zero, zero_div, sub_self, abs_zero]
      linarith
  let reserve (j : StoreSlot G A) := e (.inr j)
  let heightCost (j : StoreSlot G A) (d : Fin 16) (l : ℕ) :=
    gapCost (mainHt (reserve j).val d) (reserve j).val l
  have hheight_norm (j : StoreSlot G A) (d : Fin 16) :
      (∑ l : ↥L, |heightCost j d l.val|) ≤ t :=
    (gap_norm L (mainHt (reserve j).val d) (reserve j).val).trans (hw _ (reserve j).property)
  obtain ⟨d, _, hheight⟩ :=
    round_cost_choice (fun (_ : StoreSlot G A) (_ : Fin 16) => (1 : ℝ) / 16)
      (fun j q (l : ↥L) => heightCost j q l.val) t ht.le
      (by intro j q; norm_num) (by intro j; norm_num [sum_const, nsmul_eq_mul]) hheight_norm
  have hheight_mean (j : StoreSlot G A) (l : ℕ) :
      (∑ q : Fin 16, (1 : ℝ) / 16 * heightCost j q l) = Dcost (reserve j).val l := by
    simp only [Dcost, heightCost]
    rw [← mul_sum]
    ring
  have hheight_bill (l : ℕ) :
      |(∑ j, heightCost j (d j) l) - ∑ j, Dcost (reserve j).val l| ≤ 2 * t := by
    by_cases hl : l ∈ L
    · have herr := hheight ⟨l, hl⟩
      change |(∑ j, heightCost j (d j) l) -
        ∑ j, ∑ q : Fin 16, (1 : ℝ) / 16 * heightCost j q l| ≤ 2 * t at herr
      simpa only [hheight_mean] using herr
    · have hz (j : StoreSlot G A) (q : Fin 16) : heightCost j q l = 0 :=
        store_gap_zero hl (reserve j) q
      simp only [hz, average_gap_zero hl, sum_const_zero, sub_self, abs_zero]
      linarith
  let hit (i : OfferSlot A) : Hit := ((occurrence A i).1, (e (.inl i)).val)
  let spare (j : StoreSlot G A) : Spare := ((reserve j).val, d j)
  let H := collect hit
  let S := collect spare
  refine ⟨H, S, ?_, ?_, ?_, ?_⟩
  · change (collect hit).map Prod.fst = A.map Prod.fst
    rw [collect_map]
    exact collect_occurrences A Prod.fst
  · change (collect hit).map Prod.snd + (collect spare).map Prod.fst = N.val
    calc
      _ = collect (fun x => (e x).val) := by rw [collect_sum, collect_map, collect_map]
      _ = _ := collect_equiv_labels e
  · intro a hmem
    change a ∈ (univ : Finset (OfferSlot A)).val.map hit at hmem
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem
    have hm : (e (.inl i)).val ∈ (occurrence A i).2 :=
      (labelPool_iff hN hdis (e (.inl i)) (gx (.inl i))).mp (hg (.inl i)).symm
    exact (ha _ (occurrence_mem A i)).2 _ hm
  · intro l
    have hhit : hitBill H l = ∑ i : OfferSlot A, gapCost (occurrence A i).1.h (e (.inl i)).val l := by
      change ((collect hit).map (fun a => gapCost a.1.h a.2 l)).sum = _
      simp only [collect_map, sum_collect, hit]
    have hspare : spareBill S l = ∑ j, heightCost j (d j) l := by
      change ((collect spare).map (fun a => gapCost (mainHt a.1 a.2) a.1 l)).sum = _
      simp only [collect_map, sum_collect, spare, heightCost]
    have hsplit : (∑ x, slotCost G A N x (e x) l) = hitBill H l + ∑ j, Dcost (reserve j).val l := by
      rw [Fintype.sum_sum_type, hhit]
      rfl
    have h₁ := hperm_bill l
    have h₂ := hheight_bill l
    rw [hsplit] at h₁
    rw [← hspare] at h₂
    calc
      _ = |(spareBill S l - ∑ j, Dcost (reserve j).val l) +
          (hitBill H l + (∑ j, Dcost (reserve j).val l) - (baseBill N l + groupBill A l))| := by
        congr 1
        ring
      _ ≤ |spareBill S l - ∑ j, Dcost (reserve j).val l| +
          |hitBill H l + (∑ j, Dcost (reserve j).val l) - (baseBill N l + groupBill A l)| :=
        abs_add_le _ _
      _ ≤ 2 * t + 44 * t := add_le_add h₂ h₁
      _ = _ := by ring

end HR

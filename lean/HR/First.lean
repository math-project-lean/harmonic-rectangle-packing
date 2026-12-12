import HR.Offers
import HR.RoundingApplications
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn

/-! The first rounding assigns each slot occurrence to a pool of labels. -/

noncomputable section

open scoped BigOperators
open Finset

namespace HR

private theorem tile_width_nonneg (n : ℕ) : 0 ≤ (tile n).w := by
  exact div_nonneg zero_le_one (Nat.cast_nonneg n)

private theorem gapCost_nonneg (H : ℝ) (n l : ℕ) : 0 ≤ gapCost H n l := by
  unfold gapCost
  split
  · exact tile_width_nonneg n
  · exact le_rfl

private theorem gapCost_sum_le (H : ℝ) (n : ℕ) (L : Finset ℕ) :
    (∑ l ∈ L, gapCost H n l) ≤ (tile n).w := by
  by_cases h : bin (H - (tile n).h) ∈ L <;>
    simp [gapCost, sum_ite_eq, h, tile_width_nonneg]

private theorem Dcost_nonneg (n l : ℕ) : 0 ≤ Dcost n l := by
  unfold Dcost
  exact div_nonneg (sum_nonneg fun d _ => gapCost_nonneg (mainHt n d) n l) (by norm_num)

private theorem Dcost_sum_le (n : ℕ) (L : Finset ℕ) :
    (∑ l ∈ L, Dcost n l) ≤ (tile n).w := by
  calc
    (∑ l ∈ L, Dcost n l) =
        (∑ d : Fin 16, ∑ l ∈ L, gapCost (mainHt n d) n l) / 16 := by
      simp only [Dcost, ← sum_div]
      rw [sum_comm]
    _ ≤ (tile n).w := (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by
      calc
        _ ≤ ∑ _d : Fin 16, (tile n).w :=
          sum_le_sum fun d _ => gapCost_sum_le (mainHt n d) n L
        _ = _ := by simp [nsmul_eq_mul, mul_comm])

private theorem meanDelta_sum_abs_le (r : Box) (g : Pool) (L : Finset ℕ) (t : ℝ)
    (hg : g.Nonempty) (hw : ∀ n ∈ g, (tile n).w ≤ t) :
    (∑ l ∈ L, |meanDelta (r, g) l|) ≤ 2 * t := by
  have hc : 0 < (g.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hg)
  calc
    _ ≤ ∑ l ∈ L, (∑ n ∈ g, (gapCost r.h n l + Dcost n l)) / (g.card : ℝ) := by
      apply sum_le_sum
      intro l _
      simp only [meanDelta, abs_div, abs_of_pos hc]
      apply div_le_div_of_nonneg_right _ hc.le
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro n _
      have ha := gapCost_nonneg r.h n l
      have hb := Dcost_nonneg n l
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (∑ n ∈ g, ((∑ l ∈ L, gapCost r.h n l) + ∑ l ∈ L, Dcost n l)) /
          (g.card : ℝ) := by
      rw [← sum_div, sum_comm]
      simp_rw [sum_add_distrib]
    _ ≤ 2 * t := (div_le_iff₀ hc).mpr (by
      calc
        _ ≤ ∑ _n ∈ g, 2 * t := sum_le_sum fun n hn => by
          linarith [gapCost_sum_le r.h n L, Dcost_sum_le n L, hw n hn]
        _ = _ := by simp [nsmul_eq_mul, mul_comm])

/-- The actual row and the sixteen reservoir heights provide all possible bin coordinates. -/
private def costBins (r : Box) (n : ℕ) : Finset ℕ :=
  insert (bin (r.h - (tile n).h))
    ((univ : Finset (Fin 16)).image fun d => bin (mainHt n d - (tile n).h))

private theorem meanDelta_eq_zero (r : Box) (g : Pool) (l : ℕ)
    (h : ∀ n ∈ g, l ∉ costBins r n) : meanDelta (r, g) l = 0 := by
  unfold meanDelta
  have hz (n : ℕ) (hn : n ∈ g) : gapCost r.h n l - Dcost n l = 0 := by
    have hgap : bin (r.h - (tile n).h) ≠ l := fun he => h n hn (by
      simp [costBins, he])
    have hmain (d : Fin 16) : bin (mainHt n d - (tile n).h) ≠ l := fun he =>
      h n hn (mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ _, he⟩))
    simp [gapCost, Dcost, hgap, hmain]
  rw [sum_eq_zero (fun n hn => hz n hn), zero_div]

/-- Each usable pool gets the fraction of the slot's labels it contains. -/
private def poolWeight (s : Pool) (g : Pool) : ℝ :=
  if g ⊆ s then (g.card : ℝ) / (s.card : ℝ) else 0

private theorem pools_cover (G : Finset Pool) (s : Pool) (hcover : s ⊆ G.biUnion id)
    (hclosed : ∀ g ∈ G, ∀ n ∈ g, n ∈ s → g ⊆ s) :
    (G.filter fun g => g ⊆ s).biUnion id = s := by
  ext n
  simp only [mem_biUnion, mem_filter, id_eq]
  constructor
  · rintro ⟨g, ⟨_, hgs⟩, hng⟩
    exact hgs hng
  · intro hn
    obtain ⟨g, hg, hng⟩ := mem_biUnion.mp (hcover hn)
    exact ⟨g, ⟨hg, hclosed g hg n hng hn⟩, hng⟩

private theorem pool_average (G : Finset Pool) (s : Pool)
    (hdis : (G : Set Pool).PairwiseDisjoint id) (hne : ∀ g ∈ G, g.Nonempty)
    (hcover : s ⊆ G.biUnion id) (hclosed : ∀ g ∈ G, ∀ n ∈ g, n ∈ s → g ⊆ s)
    (f : ℕ → ℝ) :
    (∑ g : G, poolWeight s g.val * ((∑ n ∈ g.val, f n) / (g.val.card : ℝ))) =
      (∑ n ∈ s, f n) / (s.card : ℝ) := by
  have hsubset : ((G.filter fun g => g ⊆ s : Finset Pool) : Set Pool) ⊆ (G : Set Pool) :=
    fun _ hg => (mem_filter.mp hg).1
  have hdis' := hdis.subset hsubset
  calc
    _ = (∑ g : G, if g.val ⊆ s then ∑ n ∈ g.val, f n else 0) / (s.card : ℝ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro g _
      by_cases h : g.val ⊆ s
      · have hg : (g.val.card : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (card_pos.mpr (hne g.val g.property))).ne'
        simp only [poolWeight, ite_eq_left h]
        field_simp
      · simp [poolWeight, h]
    _ = _ := by
      rw [sum_coe_sort G (fun g => if g ⊆ s then ∑ n ∈ g, f n else 0),
        ← sum_filter]
      have hunion := sum_biUnion (f := f) hdis'
      rw [pools_cover G s hcover hclosed] at hunion
      exact congrArg (fun x : ℝ => x / (s.card : ℝ)) hunion.symm

private theorem sum_occurrences {m : ℕ} {α : Type} (f : Fin m → α) (v : α → ℝ) :
    (((univ : Finset (Fin m)).val.map f).map v).sum = ∑ i, v (f i) := by
  rw [Multiset.map_map, sum_eq_multiset_sum]
  rfl

/-- Round slots to whole pools with the pressure bound and the coordinatewise bill bound. -/
theorem round_first (G : Finset Pool) (A : Multiset Box) (t : ℝ) (ht : 0 < t)
    (hdis : (G : Set Pool).PairwiseDisjoint id) (hne : ∀ g ∈ G, g.Nonempty)
    (hw : ∀ g ∈ G, ∀ n ∈ g, (tile n).w ≤ t)
    (ha : ∀ r ∈ A, (slotSet r).Nonempty ∧ slotSet r ⊆ G.biUnion id ∧
      ∀ g ∈ G, ∀ n ∈ g, n ∈ slotSet r → g ⊆ slotSet r) :
    ∃ U : Multiset Offer, U.map Prod.fst = A ∧
      (∀ a ∈ U, a.2 ∈ G ∧ a.2 ⊆ slotSet a.1) ∧
      (∀ g ∈ G, ∀ n ∈ g, (((U.map Prod.snd).count g : ℕ) : ℝ) ≤
        pressure A n * (g.card : ℝ) + 4) ∧
      (∀ l : ℕ, |groupBill U l - slotBill A l| ≤ 8 * t) := by
  classical
  obtain ⟨rows, rfl⟩ : ∃ rows : List Box, (rows : Multiset Box) = A := Quot.exists_rep A
  -- A separate position for each occurrence preserves repeated boxes.
  let I := Fin rows.length
  have hrows : ((univ : Finset I).val.map rows.get) = (rows : Multiset Box) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have hsumRows (f : Box → ℝ) : ((rows : Multiset Box).map f).sum =
      ∑ i : I, f (rows.get i) := by
    rw [← hrows]
    exact sum_occurrences rows.get f
  have hslot (i : I) := ha (rows.get i) (Multiset.mem_coe.mpr (List.get_mem rows i))
  let p (i : I) (g : G) := poolWeight (slotSet (rows.get i)) g.val
  have hp (i : I) (g : G) : 0 ≤ p i g := by
    unfold p poolWeight
    split
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hsum (i : I) : ∑ g : G, p i g = 1 := by
    have hpool (g : G) : (g.val.card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr (hne g.val g.property))).ne'
    have hc : ((slotSet (rows.get i)).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr (hslot i).1)).ne'
    have hone (g : G) : (∑ _n ∈ g.val, (1 : ℝ)) / (g.val.card : ℝ) = 1 := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using div_self (hpool g)
    have hav := pool_average G (slotSet (rows.get i)) hdis hne
      (hslot i).2.1 (hslot i).2.2 (fun _ => 1)
    simp only [hone, mul_one] at hav
    simpa only [p, sum_const, nsmul_eq_mul, mul_one, div_self hc] using hav
  have hexpected (i : I) (l : ℕ) :
      (∑ g : G, p i g * meanDelta (rows.get i, g.val) l) =
        meanDelta (rows.get i, slotSet (rows.get i)) l :=
    pool_average G (slotSet (rows.get i)) hdis hne (hslot i).2.1 (hslot i).2.2
      (fun n => gapCost (rows.get i).h n l - Dcost n l)
  -- Include the support of every possible choice in the finite rounding instance.
  let L := (univ : Finset I).biUnion fun i => (G.biUnion id).biUnion (costBins (rows.get i))
  let v (i : I) (g : G) (l : L) := meanDelta (rows.get i, g.val) l.val
  have hv (i : I) (g : G) : ∑ l : L, |v i g l| ≤ 2 * t := by
    change (∑ l : L, |meanDelta (rows.get i, g.val) l.val|) ≤ 2 * t
    rw [sum_coe_sort L (fun l => |meanDelta (rows.get i, g.val) l|)]
    exact meanDelta_sum_abs_le _ _ _ _ (hne g.val g.property) (hw g.val g.property)
  have hvzero (i : I) (g : G) (l : ℕ) (hl : l ∉ L) :
      meanDelta (rows.get i, g.val) l = 0 := by
    apply meanDelta_eq_zero
    intro n hn hcost
    apply hl
    have hn' : n ∈ G.biUnion id := mem_biUnion.mpr ⟨g.val, g.property, hn⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨n, hn', hcost⟩⟩
  obtain ⟨a, hpos, hcountErr, hbillErr⟩ := round_choice p v t ht hp hsum hv
  let offer (i : I) : Offer := (rows.get i, (a i).val)
  let U := (univ : Finset I).val.map offer
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · simpa only [U, Multiset.map_map, offer, Function.comp_def] using hrows
  · intro a' ha'
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha'
    refine ⟨(a i).property, ?_⟩
    by_contra h
    change ¬ (a i).val ⊆ slotSet (rows.get i) at h
    simpa only [p, poolWeight, ite_eq_right h, lt_irrefl] using hpos i
  · intro g hg n hn
    let k : G := ⟨g, hg⟩
    have hcount : (((U.map Prod.snd).count g : ℕ) : ℝ) =
        ∑ i : I, if a i = k then (1 : ℝ) else 0 := by
      have heq (i : I) : (g = (a i).val) ↔ a i = k :=
        ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
      calc
        _ = (((univ : Finset I).filter fun i => a i = k).card : ℝ) := by
          simp only [U, Multiset.count_map, Multiset.filter_map, Multiset.card_map, offer,
            Function.comp_def, heq, Finset.card, filter_val]
        _ = _ := by rw [← sum_filter]; simp
    have hpressure : (∑ i : I, p i k) = pressure (rows : Multiset Box) n * (g.card : ℝ) := by
      rw [pressure, hsumRows, sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases h : n ∈ slotSet (rows.get i)
      · have hsub := (hslot i).2.2 g hg n hn h
        simp only [p, k, poolWeight, ite_eq_left h, ite_eq_left hsub]
        ring
      · have hsub : ¬ g ⊆ slotSet (rows.get i) := fun hs => h (hs hn)
        simp only [p, k, poolWeight, ite_eq_right h, ite_eq_right hsub, zero_mul]
    have herr := le_abs_self _ |>.trans (hcountErr k)
    rw [hcount, ← hpressure]
    linarith
  · intro l
    have hbill : groupBill U l = ∑ i : I, meanDelta (offer i) l :=
      sum_occurrences offer (meanDelta · l)
    rw [hbill, slotBill, hsumRows]
    by_cases hl : l ∈ L
    · simpa only [v, hexpected, offer] using hbillErr ⟨l, hl⟩
    · have hzero (i : I) : meanDelta (rows.get i, slotSet (rows.get i)) l = 0 := by
        rw [← hexpected]
        exact sum_eq_zero fun g _ => by rw [hvzero i g l hl, mul_zero]
      have hselected : (∑ i : I, meanDelta (offer i) l) = 0 :=
        sum_eq_zero fun i _ => hvzero i (a i) l hl
      have hslots : (∑ i : I, meanDelta (rows.get i, slotSet (rows.get i)) l) = 0 :=
        sum_eq_zero fun i _ => hzero i
      rw [hselected, hslots, sub_self, abs_zero]
      positivity

end HR


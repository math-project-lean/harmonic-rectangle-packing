import HR.Rounding
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace HR

private def matchingFiber {A G : Type} [Fintype A] [DecidableEq G]
    (g : A → G) (a : G) : Finset A :=
  univ.filter fun x => g x = a

private theorem mem_matchingFiber {A G : Type} [Fintype A] [DecidableEq G]
    {g : A → G} {a : G} {x : A} :
    x ∈ matchingFiber g a ↔ g x = a := by
  simp [matchingFiber]

private def refinedLabel {A G : Type} (g : A → G) (b : A → Bool) (x : A) : G × Bool :=
  (g x, b x)

private theorem matchingFiber_refined {A G : Type} [Fintype A] [DecidableEq G]
    (g : A → G) (b : A → Bool) (a : G) (q : Bool) :
    matchingFiber (refinedLabel g b) (a, q) =
      (matchingFiber g a).filter (fun x => b x = q) := by
  ext x
  simp [matchingFiber, refinedLabel]

private theorem card_refined {A G : Type} [Fintype A] [DecidableEq G]
    (g : A → G) (b : A → Bool) (a : G) :
    (matchingFiber (refinedLabel g b) (a, true)).card +
      (matchingFiber (refinedLabel g b) (a, false)).card = (matchingFiber g a).card := by
  rw [matchingFiber_refined, matchingFiber_refined]
  simpa only [Bool.not_eq_true] using
    (card_filter_add_card_filter_not (s := matchingFiber g a) (fun x => b x = true))

private theorem sum_refined {A G : Type} [Fintype A] [DecidableEq G]
    (g : A → G) (b : A → Bool) (a : G) (f : A → ℝ) :
    (∑ x ∈ matchingFiber (refinedLabel g b) (a, true), f x) +
      (∑ x ∈ matchingFiber (refinedLabel g b) (a, false), f x) =
      ∑ x ∈ matchingFiber g a, f x := by
  rw [matchingFiber_refined, matchingFiber_refined]
  simpa only [Bool.not_eq_true] using
    (sum_filter_add_sum_filter_not (matchingFiber g a) (fun x => b x = true) f)

private noncomputable def mean {Y : Type} (s : Finset Y) (f : Y → ℝ) : ℝ :=
  (∑ y ∈ s, f y) / (s.card : ℝ)

private noncomputable def expectedCost {X Y G R : Type} [Fintype X] [Fintype Y] [DecidableEq G]
    (gx : X → G) (gy : Y → G) (v : X → Y → R → ℝ) (r : R) : ℝ :=
  ∑ x, mean (matchingFiber gy (gx x)) (fun y => v x y r)

private theorem card_mul_mean {Y : Type} (s : Finset Y) (f : Y → ℝ) :
    (s.card : ℝ) * mean s f = ∑ y ∈ s, f y := by
  by_cases h : s.card = 0
  · simp [card_eq_zero.mp h, mean]
  · rw [mean, ← mul_div_assoc]
    exact mul_div_cancel_left₀ (∑ y ∈ s, f y)
      (show (s.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr h)

private theorem mean_refined {Y G : Type} [Fintype Y] [DecidableEq G]
    (g : Y → G) (b : Y → Bool) (a : G) (f : Y → ℝ)
    (h : 0 < (matchingFiber g a).card) :
    let s := matchingFiber g a
    let s₁ := matchingFiber (refinedLabel g b) (a, true)
    let s₀ := matchingFiber (refinedLabel g b) (a, false)
    let p := (s₁.card : ℝ) / (s.card : ℝ)
    mean s f = p * mean s₁ f + (1 - p) * mean s₀ f := by
  dsimp only
  let s := matchingFiber g a
  let s₁ := matchingFiber (refinedLabel g b) (a, true)
  let s₀ := matchingFiber (refinedLabel g b) (a, false)
  change mean s f = (s₁.card : ℝ) / (s.card : ℝ) * mean s₁ f +
    (1 - (s₁.card : ℝ) / (s.card : ℝ)) * mean s₀ f
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
  have hc : (s₁.card : ℝ) + (s₀.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast card_refined g b a
  have hratio : 1 - (s₁.card : ℝ) / (s.card : ℝ) = (s₀.card : ℝ) / (s.card : ℝ) := by
    rw [sub_eq_iff_eq_add, ← add_div, add_comm (s₀.card : ℝ), hc, div_self hn]
  calc
    _ = ((s₁.card : ℝ) * mean s₁ f + (s₀.card : ℝ) * mean s₀ f) / (s.card : ℝ) := by
      rw [card_mul_mean, card_mul_mean]
      change _ = ((∑ y ∈ matchingFiber (refinedLabel g b) (a, true), f y) +
        ∑ y ∈ matchingFiber (refinedLabel g b) (a, false), f y) / (s.card : ℝ)
      rw [sum_refined]
      rfl
    _ = _ := by simp only [hratio, add_div, mul_div_right_comm]

private theorem mean_norm {Y R : Type} [Fintype R] (s : Finset Y) (v : Y → R → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hv : ∀ y, ∑ r, |v y r| ≤ t) :
    (∑ r, |mean s (fun y => v y r)|) ≤ t := by
  by_cases hc : s.card = 0
  · simpa [card_eq_zero.mp hc, mean] using ht
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  calc
    _ ≤ ∑ r, (∑ y ∈ s, |v y r|) / (s.card : ℝ) := by
      apply sum_le_sum
      intro r _
      rw [mean, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hn.le
    _ = (∑ y ∈ s, ∑ r, |v y r|) / (s.card : ℝ) := by
      simp only [div_eq_mul_inv, sum_mul]
      exact sum_comm
    _ ≤ ((s.card : ℝ) * t) / (s.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn.le
      calc
        _ ≤ ∑ _y ∈ s, t := sum_le_sum fun y _ => hv y
        _ = _ := by simp
    _ = _ := mul_div_cancel_left₀ _ hn.ne'

-- One simultaneous split of all target groups, with the two sizes differing by at most one.
private theorem balanced_labels {Y G : Type} [Fintype Y] [DecidableEq G]
    (gy : Y → G) (n : ℕ) (hs : ∀ a, (matchingFiber gy a).card ≤ 2 ^ (n + 1)) :
    ∃ b : Y → Bool, ∀ a, (matchingFiber (refinedLabel gy b) a).card ≤ 2 ^ n := by
  classical
  have hsub (a : G) : ∃ s ⊆ matchingFiber gy a, s.card = (matchingFiber gy a).card / 2 :=
    exists_subset_card_eq (Nat.div_le_self _ _)
  choose s hsubset hcard using hsub
  let b (y : Y) : Bool := decide (y ∈ s (gy y))
  have htrue (a : G) : matchingFiber (refinedLabel gy b) (a, true) = s a := by
    ext y
    rw [matchingFiber_refined]
    constructor
    · intro hy
      obtain ⟨hy, hb⟩ := mem_filter.mp hy
      have hh := mem_matchingFiber.mp hy
      simpa [b, hh] using hb
    · intro hy
      have hm := hsubset a hy
      have hh := mem_matchingFiber.mp hm
      exact mem_filter.mpr ⟨hm, by simp [b, hh, hy]⟩
  refine ⟨b, ?_⟩
  rintro ⟨a, q⟩
  have ht := hs a
  rw [pow_succ] at ht
  have hp := card_refined gy b a
  rw [htrue, hcard] at hp
  cases q
  · omega
  · rw [htrue, hcard]
    omega

-- Every position in a group uses the same fractional proportion for its true child.
-- A single partition rounding controls the cost of all group splits together.
private theorem bisect_assignment {X Y G R : Type} [Fintype X] [Fintype Y] [Fintype G]
    [Fintype R] [DecidableEq G] (gx : X → G) (gy : Y → G) (b : Y → Bool)
    (v : X → Y → R → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (heq : ∀ a, (matchingFiber gx a).card = (matchingFiber gy a).card)
    (hv : ∀ x y, ∑ r, |v x y r| ≤ t) :
    ∃ bx : X → Bool,
      (∀ a, (matchingFiber (refinedLabel gx bx) a).card =
        (matchingFiber (refinedLabel gy b) a).card) ∧
      (∀ r, |expectedCost (refinedLabel gx bx) (refinedLabel gy b) v r -
        expectedCost gx gy v r| ≤ 4 * t) := by
  classical
  let s (a : G) := matchingFiber gy a
  let child (a : G) (q : Bool) := matchingFiber (refinedLabel gy b) (a, q)
  let p (x : X) : ℝ := ((child (gx x) true).card : ℝ) / ((s (gx x)).card : ℝ)
  let L (x : X) (r : R) := mean (child (gx x) true) (fun y => v x y r)
  let K (x : X) (r : R) := mean (child (gx x) false) (fun y => v x y r)
  let C (r : R) (x : X) := L x r - K x r
  have hsub (a : G) : child a true ⊆ s a := by
    change matchingFiber (refinedLabel gy b) (a, true) ⊆ matchingFiber gy a
    rw [matchingFiber_refined]
    exact filter_subset _ _
  have hpos (x : X) : 0 < (s (gx x)).card := by
    change 0 < (matchingFiber gy (gx x)).card
    rw [← heq]
    exact card_pos.mpr ⟨x, mem_matchingFiber.mpr rfl⟩
  have hp (x : X) : 0 ≤ p x ∧ p x ≤ 1 := by
    have hden : 0 < ((s (gx x)).card : ℝ) := Nat.cast_pos.mpr (hpos x)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast card_le_card (hsub (gx x))
  have hpsum (a : G) : (∑ x, if gx x = a then p x else 0) = ((child a true).card : ℝ) := by
    rw [← sum_filter]
    change (∑ x ∈ matchingFiber gx a, p x) = _
    calc
      _ = ∑ _x ∈ matchingFiber gx a, ((child a true).card : ℝ) / ((s a).card : ℝ) := by
        apply sum_congr rfl
        intro x hx
        simp only [p, mem_matchingFiber.mp hx]
      _ = ((s a).card : ℝ) * (((child a true).card : ℝ) / ((s a).card : ℝ)) := by
        simp only [sum_const, nsmul_eq_mul, heq, s]
      _ = _ := by
        by_cases h : (s a).card = 0
        · have hle := card_le_card (hsub a)
          have hzero : (child a true).card = 0 := by omega
          simp [h, hzero]
        · rw [← mul_div_assoc]
          exact mul_div_cancel_left₀ ((child a true).card : ℝ)
            (show ((s a).card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr h)
  have hcolumn (x : X) : ∑ r, |C r x| ≤ 2 * t := by
    have hL : (∑ r, |L x r|) ≤ t := mean_norm _ _ t ht (hv x)
    have hK : (∑ r, |K x r|) ≤ t := mean_norm _ _ t ht (hv x)
    calc
      _ ≤ ∑ r, (|L x r| + |K x r|) := sum_le_sum fun r _ => abs_sub _ _
      _ = (∑ r, |L x r|) + ∑ r, |K x r| := sum_add_distrib
      _ ≤ _ := by linarith
  obtain ⟨z, hz, hgroups, herr⟩ :=
    round_partition gx C p (2 * t) (by linarith) hp
      (fun a => ⟨(child a true).card, hpsum a⟩) hcolumn
  let bx (x : X) : Bool := decide (z x = 1)
  have hzBool (x : X) : (if bx x = true then (1 : ℝ) else 0) = z x := by
    rcases hz x with h | h <;> simp [bx, h]
  have htrue (a : G) :
      (matchingFiber (refinedLabel gx bx) (a, true)).card = (child a true).card := by
    apply Nat.cast_injective (R := ℝ)
    calc
      _ = ∑ _x ∈ matchingFiber (refinedLabel gx bx) (a, true), (1 : ℝ) := by simp
      _ = ∑ x ∈ matchingFiber gx a, z x := by
        rw [matchingFiber_refined, sum_filter]
        simp only [hzBool]
      _ = _ := by
        change (∑ x ∈ univ.filter (fun x => gx x = a), z x) = _
        rw [sum_filter, hgroups a, hpsum a]
  refine ⟨bx, ?_, ?_⟩
  · rintro ⟨a, q⟩
    cases q
    · have hxsplit := card_refined gx bx a
      have hysplit := card_refined gy b a
      have h := heq a
      have hc : (matchingFiber (refinedLabel gx bx) (a, true)).card =
          (matchingFiber (refinedLabel gy b) (a, true)).card := htrue a
      omega
    · exact htrue a
  · intro r
    have hpmean (x : X) :
        mean (s (gx x)) (fun y => v x y r) =
          p x * L x r + (1 - p x) * K x r :=
      mean_refined gy b (gx x) (fun y => v x y r) (hpos x)
    have hzmean (x : X) :
        mean (matchingFiber (refinedLabel gy b) (refinedLabel gx bx x)) (fun y => v x y r) =
          z x * L x r + (1 - z x) * K x r := by
      rcases hz x with h | h <;> simp [refinedLabel, bx, h, L, K, child]
    have hval : expectedCost (refinedLabel gx bx) (refinedLabel gy b) v r -
        expectedCost gx gy v r = ∑ x, C r x * (z x - p x) := by
      unfold expectedCost
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [hzmean, hpmean]
      dsimp only [C]
      ring
    rw [hval]
    exact (herr r).trans_eq (by ring)

private theorem permutation_of_singletons {X Y G R : Type} [Fintype X] [Fintype Y]
    [DecidableEq G] (gx : X → G) (gy : Y → G) (v : X → Y → R → ℝ)
    (heq : ∀ a, (matchingFiber gx a).card = (matchingFiber gy a).card)
    (hs : ∀ a, (matchingFiber gy a).card ≤ 1) :
    ∃ e : X ≃ Y, (∀ x, gx x = gy (e x)) ∧
      ∀ r, (∑ x, v x (e x) r) = expectedCost gx gy v r := by
  classical
  have hmatch (x : X) : ∃ y, gx x = gy y := by
    have hp : 0 < (matchingFiber gy (gx x)).card := by
      rw [← heq]
      exact card_pos.mpr ⟨x, mem_matchingFiber.mpr rfl⟩
    obtain ⟨y, hy⟩ := card_pos.mp hp
    exact ⟨y, (mem_matchingFiber.mp hy).symm⟩
  choose f hf using hmatch
  have hsingle (x : X) : matchingFiber gy (gx x) = {f x} := by
    have hfx : f x ∈ matchingFiber gy (gx x) := mem_matchingFiber.mpr (hf x).symm
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => card_le_one.mp (hs (gx x)) y hy (f x) hfx, fun h => h ▸ hfx⟩
  have hinj : Function.Injective f := by
    intro x x' h
    have hh : gx x = gx x' := (hf x).trans (h ▸ (hf x').symm)
    have hcard : (matchingFiber gx (gx x)).card ≤ 1 := by rw [heq]; exact hs _
    exact card_le_one.mp hcard x (mem_matchingFiber.mpr rfl) x' (mem_matchingFiber.mpr hh.symm)
  have hsurj : Function.Surjective f := by
    intro y
    have hp : 0 < (matchingFiber gx (gy y)).card := by
      rw [heq]
      exact card_pos.mpr ⟨y, mem_matchingFiber.mpr rfl⟩
    obtain ⟨x, hx⟩ := card_pos.mp hp
    have hy : y ∈ matchingFiber gy (gx x) := mem_matchingFiber.mpr (mem_matchingFiber.mp hx).symm
    rw [hsingle, mem_singleton] at hy
    exact ⟨x, hy.symm⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, hf, ?_⟩
  intro r
  unfold expectedCost
  apply sum_congr rfl
  intro x _
  change v x (f x) r = _
  simp [hsingle, mean]

private theorem round_by_depth {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    (v : X → Y → R → ℝ) (t : ℝ) (ht : 0 ≤ t) (hv : ∀ x y, ∑ r, |v x y r| ≤ t) :
    ∀ (n : ℕ) {G : Type} [Fintype G] [DecidableEq G] (gx : X → G) (gy : Y → G),
      (∀ a, (matchingFiber gx a).card = (matchingFiber gy a).card) →
      (∀ a, (matchingFiber gy a).card ≤ 2 ^ n) →
      ∃ e : X ≃ Y, (∀ x, gx x = gy (e x)) ∧
        ∀ r, |(∑ x, v x (e x) r) - expectedCost gx gy v r| ≤ 4 * n * t := by
  intro n
  induction n with
  | zero =>
    intro G _ _ gx gy heq hs
    obtain ⟨e, he, herr⟩ := permutation_of_singletons gx gy v heq (by simpa using hs)
    refine ⟨e, he, fun r => ?_⟩
    rw [herr r]
    simp
  | succ n ih =>
    intro G _ _ gx gy heq hs
    obtain ⟨b, hsize⟩ := balanced_labels gy n hs
    obtain ⟨bx, hcards, hstep⟩ := bisect_assignment gx gy b v t ht heq hv
    obtain ⟨e, he, herr⟩ := ih (refinedLabel gx bx) (refinedLabel gy b) hcards hsize
    refine ⟨e, fun x => congrArg Prod.fst (he x), fun r => ?_⟩
    calc
      _ ≤ |(∑ x, v x (e x) r) - expectedCost (refinedLabel gx bx) (refinedLabel gy b) v r| +
          |expectedCost (refinedLabel gx bx) (refinedLabel gy b) v r - expectedCost gx gy v r| :=
        abs_sub_le _ _ _
      _ ≤ 4 * n * t + 4 * t := add_le_add (herr r) (hstep r)
      _ = _ := by push_cast; ring

/-- Obtain a group-preserving bijection with at most `4 * n * t` discrepancy
when each group has at most `2 ^ n` elements. -/
theorem round_permutation_pow {X Y G R : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype R]
    [DecidableEq G] (n : ℕ) (gx : X → G) (gy : Y → G) (v : X → Y → R → ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (heq : ∀ a, (univ.filter fun x => gx x = a).card = (univ.filter fun y => gy y = a).card)
    (hsize : ∀ a, (univ.filter fun y => gy y = a).card ≤ 2 ^ n)
    (hv : ∀ x y, ∑ r, |v x y r| ≤ t) :
    ∃ e : X ≃ Y, (∀ x, gx x = gy (e x)) ∧
      ∀ r, |(∑ x, v x (e x) r) -
        ∑ x, (∑ y ∈ univ.filter (fun y => gy y = gx x), v x y r) /
          ((univ.filter fun y => gy y = gx x).card : ℝ)| ≤ 4 * n * t :=
  round_by_depth v t ht hv n gx gy heq hsize

/-- Simultaneously round all groups of size at most 2048 to a bijection,
with at most eleven bisection steps. -/
theorem round_permutation {X Y G R : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype R]
    [DecidableEq G] (gx : X → G) (gy : Y → G) (v : X → Y → R → ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (heq : ∀ a, (univ.filter fun x => gx x = a).card = (univ.filter fun y => gy y = a).card)
    (hsize : ∀ a, (univ.filter fun y => gy y = a).card ≤ 2048)
    (hv : ∀ x y, ∑ r, |v x y r| ≤ t) :
    ∃ e : X ≃ Y, (∀ x, gx x = gy (e x)) ∧
      ∀ r, |(∑ x, v x (e x) r) -
        ∑ x, (∑ y ∈ univ.filter (fun y => gy y = gx x), v x y r) /
          ((univ.filter fun y => gy y = gx x).card : ℝ)| ≤ 44 * t := by
  obtain ⟨e, he, herr⟩ := round_permutation_pow 11 gx gy v t ht heq hsize hv
  refine ⟨e, he, fun r => ?_⟩
  have h44 : (4 : ℝ) * (↑(11 : ℕ) : ℝ) = 44 := by norm_num
  simpa only [h44] using herr r

end HR

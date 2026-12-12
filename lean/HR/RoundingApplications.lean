import HR.Rounding
import HR.RoundingBisection
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace HR

private theorem sum_choice_fiber {I G : Type} [Fintype I] [Fintype G] [DecidableEq I]
    (f : I × G → ℝ) (i : I) :
    (∑ z : I × G, if z.1 = i then f z else 0) = ∑ g, f (i, g) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : I, if j = i then ∑ g, f (j, g) else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]
    _ = _ := by simp

/-- Select one supported option at each position, with discrepancy at most
twice the bound on an option's total absolute cost. -/
theorem round_cost_choice {I G R : Type} [Fintype I] [Fintype G] [Fintype R]
    (p : I → G → ℝ) (v : I → G → R → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i g, 0 ≤ p i g) (hsum : ∀ i, ∑ g, p i g = 1)
    (hv : ∀ i g, ∑ r, |v i g r| ≤ t) :
    ∃ a : I → G, (∀ i, 0 < p i (a i)) ∧
      ∀ r, |(∑ i, v i (a i) r) - ∑ i, ∑ g, p i g * v i g r| ≤ 2 * t := by
  classical
  let x (z : I × G) := p z.1 z.2
  let C (r : R) (z : I × G) := v z.1 z.2 r
  have hx (z : I × G) : 0 ≤ x z ∧ x z ≤ 1 := by
    refine ⟨hp z.1 z.2, ?_⟩
    rw [← hsum z.1]
    exact single_le_sum (fun g _ => hp z.1 g) (mem_univ z.2)
  have hg (i : I) : ∃ k : ℕ, (∑ z : I × G, if z.1 = i then x z else 0) = (k : ℝ) := by
    refine ⟨1, ?_⟩
    rw [sum_choice_fiber, Nat.cast_one]
    exact hsum i
  obtain ⟨y, hy, hgroup, herr, hfixed⟩ :=
    round_partition_fixed Prod.fst C x t ht hx hg (fun z => hv z.1 z.2)
  have hySum (i : I) : (∑ g, y (i, g)) = 1 := by
    simpa only [sum_choice_fiber] using (hgroup i).trans (by
      rw [sum_choice_fiber]
      exact hsum i)
  have hone (i : I) : ∃ a, y (i, a) = 1 ∧ ∀ g, y (i, g) = 1 → g = a := by
    let s := (univ : Finset G).filter fun g => y (i, g) = 1
    have hcount : (s.card : ℝ) = ∑ g, y (i, g) := by
      calc
        _ = ∑ _g ∈ s, (1 : ℝ) := by simp
        _ = ∑ g : G, if y (i, g) = 1 then (1 : ℝ) else 0 := sum_filter _ _
        _ = _ := by
          apply sum_congr rfl
          intro g _
          rcases hy (i, g) with h | h <;> simp [h]
    have hs : s.card = 1 := Nat.cast_injective (R := ℝ) (by
      simpa only [hySum i, Nat.cast_one] using hcount)
    obtain ⟨a, ha⟩ := card_eq_one.mp hs
    have hmem (g : G) : g ∈ s ↔ y (i, g) = 1 := by simp [s]
    exact ⟨a, (hmem a).mp (by rw [ha]; exact mem_singleton_self a), fun g hg => by
      have hm := (hmem g).mpr hg
      rwa [ha, mem_singleton] at hm⟩
  choose a ha hu using hone
  refine ⟨a, ?_, ?_⟩
  · intro i
    refine lt_of_le_of_ne (hp i (a i)) ?_
    intro h
    have hzero : x (i, a i) = 0 := h.symm
    have hyzero := hfixed (i, a i) (Or.inl hzero)
    rw [hzero] at hyzero
    linarith [ha i]
  · intro r
    have hcalc : (∑ z : I × G, C r z * (y z - x z)) =
        (∑ i, v i (a i) r) - ∑ i, ∑ g, p i g * v i g r := by
      rw [Fintype.sum_prod_type, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have hselected : (∑ g, v i g r * y (i, g)) = v i (a i) r := by
        calc
          _ = ∑ g : G, if g = a i then v i g r else 0 := by
            apply sum_congr rfl
            intro g _
            by_cases h : g = a i
            · subst g
              simp [ha i]
            · have hz : y (i, g) = 0 := (hy (i, g)).resolve_right (fun h1 => h (hu i g h1))
              simp [h, hz]
          _ = _ := by simp
      simp only [C, x, mul_sub, sum_sub_distrib, hselected]
      congr 1
      apply sum_congr rfl
      intro g _
      exact mul_comm _ _
    rw [← hcalc]
    exact herr r

/-- Select an option at each position and control both the number of selections
of each option and the total cost in each coordinate. -/
theorem round_choice {I G R : Type} [Fintype I] [Fintype G] [Fintype R] [DecidableEq G]
    (p : I → G → ℝ) (v : I → G → R → ℝ) (t : ℝ) (ht : 0 < t)
    (hp : ∀ i g, 0 ≤ p i g) (hsum : ∀ i, ∑ g, p i g = 1)
    (hv : ∀ i g, ∑ r, |v i g r| ≤ 2 * t) :
    ∃ a : I → G, (∀ i, 0 < p i (a i)) ∧
      (∀ g, |(∑ i, if a i = g then (1 : ℝ) else 0) - ∑ i, p i g| ≤ 4) ∧
      ∀ r, |(∑ i, v i (a i) r) - ∑ i, ∑ g, p i g * v i g r| ≤ 8 * t := by
  classical
  have ht2 : 0 < 2 * t := by linarith
  let w (i : I) (g : G) : G ⊕ R → ℝ
    | .inl k => if k = g then 2 * t else 0
    | .inr r => v i g r
  have hw (i : I) (g : G) : ∑ r, |w i g r| ≤ 4 * t := by
    rw [Fintype.sum_sum_type]
    have hcount : (∑ k : G, |w i g (.inl k)|) = 2 * t := by
      calc
        _ = ∑ k : G, if k = g then 2 * t else 0 := by
          apply sum_congr rfl
          intro k _
          by_cases h : k = g <;> simp [w, h, abs_of_nonneg ht2.le]
        _ = _ := by simp
    rw [hcount]
    change 2 * t + ∑ r, |v i g r| ≤ 4 * t
    linarith [hv i g]
  obtain ⟨a, ha, herr⟩ :=
    round_cost_choice p w (4 * t) (by linarith) hp hsum hw
  refine ⟨a, ha, ?_, ?_⟩
  · intro g
    have hactual :
        (∑ i, w i (a i) (.inl g)) = (2 * t) * ∑ i, if a i = g then (1 : ℝ) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases h : a i = g
      · simp [w, h]
      · simp [w, h, Ne.symm h]
    have hexpected :
        (∑ i, ∑ k, p i k * w i k (.inl g)) = (2 * t) * ∑ i, p i g := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ k : G, if g = k then (2 * t) * p i k else 0 := by
          apply sum_congr rfl
          intro k _
          by_cases h : g = k <;> simp [w, h, mul_comm]
        _ = _ := by simp
    have h := herr (.inl g)
    rw [hactual, hexpected, ← mul_sub, abs_mul, abs_of_pos ht2] at h
    apply (mul_le_mul_iff_right₀ ht2).mp
    exact h.trans_eq (by ring)
  · intro r
    exact (herr (.inr r)).trans_eq (by ring)

end HR

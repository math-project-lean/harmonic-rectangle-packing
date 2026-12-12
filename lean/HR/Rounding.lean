import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace HR

private noncomputable def fractional {I : Type*} [Fintype I] (x : I → ℝ) : Finset I := by
  classical
  exact univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1

private theorem mem_fractional {I : Type*} [Fintype I] {x : I → ℝ} {i : I} :
    i ∈ fractional x ↔ x i ≠ 0 ∧ x i ≠ 1 := by
  classical
  simp [fractional]

private theorem not_mem_fractional {I : Type*} [Fintype I] {x : I → ℝ} {i : I} :
    i ∉ fractional x ↔ x i = 0 ∨ x i = 1 := by
  classical
  rw [mem_fractional]
  by_cases h : x i = 0 <;> simp [h]

private theorem fractional_bounds {I : Type*} [Fintype I] {x : I → ℝ} {i : I}
    (hx : 0 ≤ x i ∧ x i ≤ 1) (hi : i ∈ fractional x) :
    0 < x i ∧ x i < 1 := by
  have hi' := mem_fractional.mp hi
  exact ⟨lt_of_le_of_ne hx.1 hi'.1.symm, lt_of_le_of_ne hx.2 hi'.2⟩

private def groupCoeff {I G : Type*} [DecidableEq G] (g : I → G) (a : G) (i : I) :
    ℝ :=
  if g i = a then 1 else 0

private def dot {I : Type*} [Fintype I] (c v : I → ℝ) : ℝ :=
  ∑ i, c i * v i

private theorem dot_groupCoeff {I G : Type*} [Fintype I] [DecidableEq G]
    (g : I → G) (a : G) (v : I → ℝ) :
    dot (groupCoeff g a) v = ∑ i, if g i = a then v i else 0 := by
  simp [dot, groupCoeff, ite_mul]

private theorem dot_step {I : Type*} [Fintype I] (c x v : I → ℝ) (t : ℝ) :
    dot c (fun i => x i + t * v i) = dot c x + t * dot c v := by
  simp only [dot, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem dot_subtract {I : Type*} [Fintype I] (c x y : I → ℝ) :
    (∑ i, c i * (y i - x i)) = dot c y - dot c x := by
  simp only [dot, mul_sub, sum_sub_distrib]

-- In an integral group a single fractional entry would lie between consecutive integers.
private theorem two_le_fractional_fiber {I G : Type*} [Fintype I] [DecidableEq G]
    (g : I → G) (x : I → ℝ) (a : G) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ha : ∃ k : ℕ, (∑ i, if g i = a then x i else 0) = (k : ℝ))
    (hne : ((fractional x).filter fun i => g i = a).Nonempty) :
    2 ≤ ((fractional x).filter fun i => g i = a).card := by
  classical
  by_contra! hcard
  have hone : ((fractional x).filter fun i => g i = a).card = 1 := by
    have hpos := card_pos.mpr hne
    omega
  obtain ⟨j, hj⟩ := card_eq_one.mp hone
  have hjmem : j ∈ (fractional x).filter (fun i => g i = a) := by
    rw [hj]
    exact mem_singleton_self j
  obtain ⟨hjf, hja⟩ := mem_filter.mp hjmem
  obtain ⟨hj0, hj1⟩ := fractional_bounds (hx j) hjf
  let ones := (univ : Finset I).filter fun i => g i = a ∧ x i = 1
  have hcount : (∑ i : I, if i ∈ ones then (1 : ℝ) else 0) = (ones.card : ℝ) := by
    rw [← sum_filter]
    simp
  have hsum : (∑ i, if g i = a then x i else 0) = x j + (ones.card : ℝ) := by
    calc
      _ = ∑ i : I, ((if i = j then x j else 0) + if i ∈ ones then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hij : i = j
        · subst i
          simp [ones, hja, ne_of_lt hj1]
        · by_cases hia : g i = a
          · have hif : i ∉ fractional x := by
              intro hi
              have hmem : i ∈ (fractional x).filter (fun i => g i = a) :=
                mem_filter.mpr ⟨hi, hia⟩
              rw [hj, mem_singleton] at hmem
              exact hij hmem
            rcases not_mem_fractional.mp hif with hi | hi <;> simp [ones, hij, hia, hi]
          · simp [ones, hij, hia]
      _ = _ := by
        rw [sum_add_distrib, hcount]
        simp
  obtain ⟨k, hk⟩ := ha
  have hlt : (ones.card : ℝ) < (k : ℝ) := by linarith
  have hle : ((ones.card + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (Nat.cast_lt.mp hlt)
  simp only [Nat.cast_add, Nat.cast_one] at hle
  linarith

private theorem groups_card_bound {I G : Type*} [Fintype I] [DecidableEq G]
    (g : I → G) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hgroup : ∀ a, ∃ k : ℕ, (∑ i, if g i = a then x i else 0) = (k : ℝ)) :
    2 * ((fractional x).image g).card ≤ (fractional x).card := by
  classical
  calc
    _ = ∑ _a ∈ (fractional x).image g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ (fractional x).image g, ((fractional x).filter fun i => g i = a).card := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact two_le_fractional_fiber g x (g i) hx (hgroup (g i)) ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    _ = _ := (card_eq_sum_card_fiberwise fun _ hi => mem_image_of_mem g hi).symm

private def rowMass {I R : Type*} (C : R → I → ℝ) (f : Finset I) (r : R) : ℝ :=
  ∑ i ∈ f, |C r i|

private noncomputable def heavyRows {I R : Type*} [Fintype R] (C : R → I → ℝ) (D : ℝ)
    (f : Finset I) : Finset R := by
  classical
  exact univ.filter fun r => 2 * D < rowMass C f r

private theorem mem_heavyRows {I R : Type*} [Fintype R] {C : R → I → ℝ} {D : ℝ}
    {f : Finset I} {r : R} :
    r ∈ heavyRows C D f ↔ 2 * D < rowMass C f r := by
  classical
  simp [heavyRows]

-- Each heavy row uses strictly more than twice one column's allowance.
private theorem heavy_card_bound {I R : Type*} [Fintype R]
    (C : R → I → ℝ) (D : ℝ) (hD : 0 ≤ D) (hC : ∀ i, ∑ r, |C r i| ≤ D)
    {f : Finset I} (hf : f.Nonempty) :
    2 * (heavyRows C D f).card < f.card := by
  classical
  let b := heavyRows C D f
  change 2 * b.card < f.card
  by_cases hb : b.Nonempty
  · have hsum_lt : (b.card : ℝ) * (2 * D) < ∑ r ∈ b, rowMass C f r := by
      calc
        _ = ∑ _r ∈ b, 2 * D := by simp
        _ < _ := sum_lt_sum_of_nonempty hb (fun _ hr => mem_heavyRows.mp hr)
    have hsum_le : (∑ r ∈ b, rowMass C f r) ≤ (f.card : ℝ) * D := by
      calc
        _ ≤ ∑ r, rowMass C f r :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
            intro r _ _
            exact sum_nonneg fun i _ => abs_nonneg (C r i))
        _ = ∑ i ∈ f, ∑ r, |C r i| := sum_comm
        _ ≤ ∑ _i ∈ f, D := sum_le_sum fun i _ => hC i
        _ = _ := by simp
    have hlt := lt_of_lt_of_le hsum_lt hsum_le
    have hDp : 0 < D := lt_of_le_of_ne hD (by
      intro h
      simp [← h] at hlt)
    have hscaled : D * ((2 * b.card : ℕ) : ℝ) < D * (f.card : ℝ) := by
      calc
        _ = (b.card : ℝ) * (2 * D) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
        _ < (f.card : ℝ) * D := hlt
        _ = _ := mul_comm _ _
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ hDp).mp hscaled)
  · have he : b = ∅ := not_nonempty_iff_eq_empty.mp hb
    simpa [he] using card_pos.mpr hf

private theorem exists_kernel_vector {I J : Type*} [Fintype I] [Fintype J]
    (M : J → I → ℝ) (hcard : Fintype.card J < Fintype.card I) :
    ∃ v : I → ℝ, (∃ i, v i ≠ 0) ∧ ∀ j, dot (M j) v = 0 := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v j => dot (M j) v
      map_add' := by
        intro v w
        funext j
        simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intro t v
        funext j
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        apply sum_congr rfl
        intro i _
        ring }
  have hn : ¬ Function.Injective L := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
    exact (not_le.mpr hcard) h
  obtain ⟨v, w, hvw, hne⟩ := Function.not_injective_iff.mp hn
  have hzero : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  refine ⟨v - w, ?_, fun j => congrFun hzero j⟩
  by_contra! hz
  apply hne
  funext i
  exact sub_eq_zero.mp (hz i)

private theorem dot_extend {I : Type*} [Fintype I] [DecidableEq I]
    (f : Finset I) (c : I → ℝ) (v : f → ℝ) :
    dot c (fun i => if hi : i ∈ f then v ⟨i, hi⟩ else 0) =
      dot (fun i : f => c i) v := by
  unfold dot
  calc
    _ = ∑ i ∈ f, c i * (if hi : i ∈ f then v ⟨i, hi⟩ else 0) :=
      (sum_subset (subset_univ _) (fun i _ hi => by simp [hi])).symm
    _ = _ := by
      rw [← sum_coe_sort f]
      apply sum_congr rfl
      intro i _
      simp [i.property]

private theorem rounding_direction {I G R : Type*} [Fintype I] [DecidableEq G]
    (g : I → G) (C : R → I → ℝ) (f : Finset I) (b : Finset R)
    (hcard : (f.image g).card + b.card < f.card) :
    ∃ v : I → ℝ, (∃ i, v i ≠ 0) ∧ (∀ i, i ∉ f → v i = 0) ∧
      (∀ a, dot (groupCoeff g a) v = 0) ∧ (∀ r ∈ b, dot (C r) v = 0) := by
  classical
  let M : (↥(f.image g) ⊕ ↥b) → ↥f → ℝ
    | .inl a => fun i => groupCoeff g a i
    | .inr r => fun i => C r i
  obtain ⟨w, ⟨j, hj⟩, hker⟩ := exists_kernel_vector M (by simpa using hcard)
  let v (i : I) : ℝ := if hi : i ∈ f then w ⟨i, hi⟩ else 0
  refine ⟨v, ⟨j, ?_⟩, ?_, ?_, ?_⟩
  · simpa [v, j.property] using hj
  · intro i hi
    simp [v, hi]
  · intro a
    by_cases ha : a ∈ f.image g
    · rw [show v = (fun i => if hi : i ∈ f then w ⟨i, hi⟩ else 0) from rfl, dot_extend]
      exact hker (.inl ⟨a, ha⟩)
    · apply sum_eq_zero
      intro i _
      by_cases hi : i ∈ f
      · have hne : g i ≠ a := fun he => ha (he ▸ mem_image_of_mem g hi)
        simp [groupCoeff, hne]
      · simp [v, hi]
  · intro r hr
    rw [show v = (fun i => if hi : i ∈ f then w ⟨i, hi⟩ else 0) from rfl, dot_extend]
    exact hker (.inr ⟨r, hr⟩)

-- The minimum of the positive times to the boundary gives a feasible step.
private theorem move_to_boundary {I : Type*} [Fintype I] (x v : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : ∃ i, v i ≠ 0)
    (hfixed : ∀ i, i ∉ fractional x → v i = 0) :
    ∃ t : ℝ, (∀ i, 0 ≤ x i + t * v i ∧ x i + t * v i ≤ 1) ∧
      (∃ j ∈ fractional x, x j + t * v j = 0 ∨ x j + t * v j = 1) := by
  classical
  let movable := (fractional x).filter fun i => v i ≠ 0
  have hmem (i : I) (hi : v i ≠ 0) : i ∈ movable := by
    refine mem_filter.mpr ⟨?_, hi⟩
    by_contra hn
    exact hi (hfixed i hn)
  let time (i : I) : ℝ := if 0 < v i then (1 - x i) / v i else x i / (-v i)
  obtain ⟨j, hj, hmin⟩ := exists_min_image movable time (by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, hmem i hi⟩)
  obtain ⟨hjf, hjv⟩ := mem_filter.mp hj
  obtain ⟨hj0, hj1⟩ := fractional_bounds (hx j) hjf
  have ht : 0 < time j := by
    by_cases hp : 0 < v j
    · simpa [time, hp] using div_pos (sub_pos.mpr hj1) hp
    · have hn := lt_of_le_of_ne (le_of_not_gt hp) hjv
      simpa [time, hp] using div_pos hj0 (neg_pos.mpr hn)
  refine ⟨time j, ?_, j, hjf, ?_⟩
  · intro i
    by_cases hi : v i = 0
    · simpa [hi] using hx i
    have hle := hmin i (hmem i hi)
    by_cases hp : 0 < v i
    · have hb : time j * v i ≤ 1 - x i := (le_div_iff₀ hp).mp (by simpa [time, hp] using hle)
      exact ⟨add_nonneg (hx i).1 (mul_nonneg ht.le hp.le), by linarith⟩
    · have hn := lt_of_le_of_ne (le_of_not_gt hp) hi
      have hb : time j * (-v i) ≤ x i :=
        (le_div_iff₀ (neg_pos.mpr hn)).mp (by simpa [time, hp] using hle)
      have hprod := mul_nonpos_of_nonneg_of_nonpos ht.le hn.le
      rw [mul_neg] at hb
      exact ⟨by linarith, by linarith [(hx i).2]⟩
  · by_cases hp : 0 < v j
    · right
      rw [show time j = (1 - x j) / v j by simp [time, hp], div_mul_cancel₀ _ (ne_of_gt hp)]
      ring
    · left
      calc
        _ = x j - time j * (-v j) := by ring
        _ = 0 := by
          rw [show time j = x j / (-v j) by simp [time, hp],
            div_mul_cancel₀ _ (neg_ne_zero.mpr hjv), sub_self]

private theorem row_error_of_fixed {I R : Type*} [Fintype I]
    (C : R → I → ℝ) (r : R) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hfixed : ∀ i, x i = 0 ∨ x i = 1 → y i = x i) :
    |∑ i, C r i * (y i - x i)| ≤ rowMass C (fractional x) r := by
  calc
    _ ≤ ∑ i, |C r i * (y i - x i)| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ fractional x, |C r i * (y i - x i)| := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [hfixed i (not_mem_fractional.mp hi), sub_self, mul_zero, abs_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have h : |y i - x i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hy i).1, (hx i).2], by linarith [(hy i).2, (hx i).1]⟩
      simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (C r i))

/-- Round a fractional assignment while preserving every group sum and every
coordinate already at an endpoint. The error in each row is at most twice the
column bound. -/
theorem round_partition_fixed {I G R : Type*} [Fintype I] [Fintype G] [Fintype R]
    [DecidableEq G] (g : I → G) (C : R → I → ℝ) (x : I → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hgroup : ∀ a, ∃ k : ℕ, ∑ i, (if g i = a then x i else 0) = (k : ℝ))
    (hC : ∀ i, ∑ r, |C r i| ≤ D) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ a, (∑ i, if g i = a then y i else 0) = (∑ i, if g i = a then x i else 0)) ∧
      (∀ r, |∑ i, C r i * (y i - x i)| ≤ 2 * D) ∧
      (∀ i, x i = 0 ∨ x i = 1 → y i = x i) := by
  classical
  suffices h : ∀ (n : ℕ) (z : I → ℝ), (fractional z).card = n →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      (∀ a, ∃ k : ℕ, ∑ i, (if g i = a then z i else 0) = (k : ℝ)) →
      ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
        (∀ a, (∑ i, if g i = a then y i else 0) = (∑ i, if g i = a then z i else 0)) ∧
        (∀ r, |∑ i, C r i * (y i - z i)| ≤ 2 * D) ∧
        (∀ i, z i = 0 ∨ z i = 1 → y i = z i) by
    exact h _ x rfl hx hgroup
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hn hz hgroup_z
    by_cases hf : (fractional z).Nonempty
    · have hg := groups_card_bound g z hz hgroup_z
      have hr := heavy_card_bound C D hD hC hf
      have hcount : ((fractional z).image g).card +
          (heavyRows C D (fractional z)).card < (fractional z).card := by omega
      obtain ⟨v, hv, hvfixed, hvg, hvr⟩ := rounding_direction g C _ _ hcount
      obtain ⟨t, ht, j, hj, hhit⟩ := move_to_boundary z v hz hv hvfixed
      let w (i : I) : ℝ := z i + t * v i
      have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := ht
      have hwfixed (i : I) (hi : z i = 0 ∨ z i = 1) : w i = z i := by
        simp [w, hvfixed i (not_mem_fractional.mpr hi)]
      have hsubset : fractional w ⊆ fractional z := by
        intro i hi
        by_contra h
        have he := not_mem_fractional.mp h
        exact (not_mem_fractional.mpr (by rw [hwfixed i he]; exact he)) hi
      have hlt : (fractional w).card < n := by
        rw [← hn]
        exact card_lt_card ((ssubset_iff_of_subset hsubset).mpr ⟨j, hj, not_mem_fractional.mpr hhit⟩)
      have hwg (a : G) :
          (∑ i, if g i = a then w i else 0) = (∑ i, if g i = a then z i else 0) := by
        rw [← dot_groupCoeff, ← dot_groupCoeff]
        change dot (groupCoeff g a) (fun i => z i + t * v i) = _
        rw [dot_step, hvg a, mul_zero, add_zero]
      have hgroup_w (a : G) : ∃ k : ℕ, (∑ i, if g i = a then w i else 0) = (k : ℝ) := by
        rw [hwg a]
        exact hgroup_z a
      obtain ⟨y, hy, hyg, herror, hyfixed⟩ := ih _ hlt w rfl hw hgroup_w
      have hfixed (i : I) (hi : z i = 0 ∨ z i = 1) : y i = z i := by
        exact (hyfixed i (hwfixed i hi ▸ hi)).trans (hwfixed i hi)
      have hybounds (i : I) : 0 ≤ y i ∧ y i ≤ 1 := by
        rcases hy i with hi | hi <;> simp [hi]
      refine ⟨y, hy, fun a => (hyg a).trans (hwg a), ?_, hfixed⟩
      intro r
      by_cases hm : r ∈ heavyRows C D (fractional z)
      · have hwr : dot (C r) w = dot (C r) z := by
          change dot (C r) (fun i => z i + t * v i) = _
          rw [dot_step, hvr r hm, mul_zero, add_zero]
        rw [dot_subtract, ← hwr, ← dot_subtract]
        exact herror r
      · have hsmall : rowMass C (fractional z) r ≤ 2 * D :=
          le_of_not_gt fun h => hm (mem_heavyRows.mpr h)
        exact (row_error_of_fixed C r hz hybounds hfixed).trans hsmall
    · refine ⟨z, fun i => not_mem_fractional.mp (fun hi => hf ⟨i, hi⟩),
        fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro r
      simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hD

/-- Round an assignment with integral group sums, with error at most twice the
maximum permitted column sum of absolute values. -/
theorem round_partition {I G R : Type*} [Fintype I] [Fintype G] [Fintype R] [DecidableEq G]
    (g : I → G) (C : R → I → ℝ) (x : I → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hgroup : ∀ a, ∃ k : ℕ, ∑ i, (if g i = a then x i else 0) = (k : ℝ))
    (hC : ∀ i, ∑ r, |C r i| ≤ D) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ a, (∑ i, if g i = a then y i else 0) = (∑ i, if g i = a then x i else 0)) ∧
      (∀ r, |∑ i, C r i * (y i - x i)| ≤ 2 * D) := by
  obtain ⟨y, hy, hg, hr, _⟩ := round_partition_fixed g C x D hD hx hgroup hC
  exact ⟨y, hy, hg, hr⟩

end HR

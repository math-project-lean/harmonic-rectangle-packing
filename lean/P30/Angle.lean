import P30.Evidence.Answer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
Local comparison with Left to Solve, Mathoverflow34145.rectangles_pack_unit_square.
The seven definitions below and the goal in of_packing are extracted from
https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Mathoverflow/34145.lean
Copyright 2025 The Formal Conjectures Authors. Licensed under Apache 2.0
https://www.apache.org/licenses/LICENSE-2.0

This standalone check uses local Mathlib and packing definitions.
It omits the upstream attributes and proves the assertion from P30.Evidence.answer.
No upstream conjecture is imported as a theorem.
-/

open Real
namespace Mathoverflow34145

structure Rectangle : Type where
  width : ℝ
  height : ℝ
  start : ℝ × ℝ
  rotation : Angle

noncomputable def rigidMotion (start : ℝ × ℝ) (θ : Angle) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (start.1 + p.1 * θ.cos - p.2 * θ.sin, start.2 + p.1 * θ.sin + p.2 * θ.cos)

noncomputable def scale (x y : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (x * p.1, y * p.2)

def unitSquare : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

def Rectangle.toSet (r : Rectangle) : Set (ℝ × ℝ) :=
  rigidMotion r.start r.rotation '' (scale r.width r.height '' unitSquare)

structure Configuration : Type where
  rect (n : ℕ) : Rectangle
  rect_width (n : ℕ) : (rect n).width = 1 / (n + 1)
  rect_height (n : ℕ) : (rect n).height = 1 / (n + 2)

def Configuration.IsPacking (c : Configuration) : Prop :=
  Pairwise fun m n ↦ interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅

namespace Bridge
open HarmonicPacking Set

-- With a quarter turn the original lower left corner becomes the lower right.
noncomputable def tile (n : ℕ) (p : Placement) : Rectangle where
  width := longSide n
  height := shortSide n
  start := if p.rotated then (p.x + shortSide n, p.y) else (p.x, p.y)
  rotation := if p.rotated then ((π / 2 : ℝ) : Angle) else 0

noncomputable def configuration (p : ℕ → Placement) : Configuration where
  rect n := tile n (p n)
  rect_width _ := rfl
  rect_height _ := rfl

private theorem scale_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scale a b '' unitSquare = Icc 0 a ×ˢ Icc 0 b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,y⟩, ⟨hx,hx',hy,hy'⟩, rfl⟩
    exact ⟨⟨mul_nonneg ha.le hx, mul_le_of_le_one_right ha.le hx'⟩,
      mul_nonneg hb.le hy, mul_le_of_le_one_right hb.le hy'⟩
  · rintro ⟨u,v⟩ ⟨⟨hu,hu'⟩,hv,hv'⟩
    refine ⟨(u/a, v/b), ⟨div_nonneg hu ha.le, (div_le_one ha).mpr hu',
      div_nonneg hv hb.le, (div_le_one hb).mpr hv'⟩, ?_⟩
    exact Prod.ext (mul_div_cancel₀ u ha.ne') (mul_div_cancel₀ v hb.ne')

theorem tile_eq (n : ℕ) (p : Placement) :
    (tile n p).toSet = rectangle n p := by
  unfold Rectangle.toSet tile
  rw [scale_image (longSide_pos n) (shortSide_pos n)]
  cases h : p.rotated
  · simp only [h, Bool.false_eq_true, ite_false, rectangle, width, height]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x,y⟩, ⟨⟨hx,hx'⟩,hy,hy'⟩, rfl⟩
      simp only [rigidMotion, Angle.cos_zero, Angle.sin_zero, mul_one, mul_zero,
        sub_zero, add_zero, mem_prod, mem_Icc]
      exact ⟨⟨le_add_of_nonneg_right hx, add_le_add le_rfl hx'⟩,
        le_add_of_nonneg_right hy, add_le_add le_rfl hy'⟩
    · rintro ⟨u,v⟩ ⟨⟨hu,hu'⟩,hv,hv'⟩
      refine ⟨(u-p.x, v-p.y), ⟨⟨sub_nonneg.mpr hu, sub_le_iff_le_add'.mpr hu'⟩,
        sub_nonneg.mpr hv, sub_le_iff_le_add'.mpr hv'⟩, ?_⟩
      simp [rigidMotion]
  · simp only [h, ite_true, rectangle, width, height]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x,y⟩, ⟨⟨hx,hx'⟩,hy,hy'⟩, rfl⟩
      simp only [rigidMotion, Angle.cos_coe, Angle.sin_coe, Real.cos_pi_div_two,
        Real.sin_pi_div_two, mul_one, mul_zero, add_zero, mem_prod, mem_Icc]
      exact ⟨⟨le_sub_iff_add_le.mpr (add_le_add le_rfl hy'), sub_le_self _ hy⟩,
        le_add_of_nonneg_right hx, add_le_add le_rfl hx'⟩
    · rintro ⟨u,v⟩ ⟨⟨hu,hu'⟩,hv,hv'⟩
      refine ⟨(v-p.y, p.x + shortSide n - u),
        ⟨⟨sub_nonneg.mpr hv, sub_le_iff_le_add'.mpr hv'⟩,
          sub_nonneg.mpr hu', sub_le_iff_le_add'.mpr (add_le_add_left hu _)⟩, ?_⟩
      simp [rigidMotion]

theorem of_packing (h : UnitSquareQuestion) :
    ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨inside,sep⟩ := (geometric_iff p).mp hp
  refine ⟨configuration p, ?_, ?_⟩
  · intro n
    change (tile n (p n)).toSet ⊆ unitSquare
    rw [tile_eq]
    intro z hz
    obtain ⟨⟨a,b⟩,c,d⟩ := inside n hz
    exact ⟨a,b,c,d⟩
  · intro i j hij
    change interior (tile i (p i)).toSet ∩ interior (tile j (p j)).toSet = ∅
    rw [tile_eq, tile_eq]
    exact (sep hij).inter_eq

end Bridge

theorem rectangles_pack_unit_square :
    ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking := by
  exact Bridge.of_packing HarmonicPacking.unit_square_packing

#check rectangles_pack_unit_square
#print axioms rectangles_pack_unit_square
end Mathoverflow34145

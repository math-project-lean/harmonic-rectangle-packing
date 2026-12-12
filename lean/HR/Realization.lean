import HarmonicPacking
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Set-theoretic interpretation of the original coordinate conditions.
Each tile is closed. It is the open interiors that must be disjoint.
Even their union leaves a Lebesgue null subset of the square. -/
noncomputable section
namespace HarmonicPacking
open Set MeasureTheory Filter Topology

def rectangle (k : ℕ) (p : Placement) : Set (ℝ × ℝ) :=
  Icc p.x (p.x + width k p) ×ˢ Icc p.y (p.y + height k p)
def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem dimensions (k : ℕ) (p : Placement) :
    (width k p = 1/((k:ℝ)+1) ∧ height k p = 1/((k:ℝ)+2)) ∨
    (width k p = 1/((k:ℝ)+2) ∧ height k p = 1/((k:ℝ)+1)) := by
  cases he : p.rotated <;> simp [width,height,longSide,shortSide,he]

theorem side_pos (k : ℕ) (p : Placement) : 0 < width k p ∧ 0 < height k p := by
  cases he : p.rotated <;>
    simp [width,height,he,longSide_pos,shortSide_pos]

theorem fits_iff_subset (k : ℕ) (p : Placement) :
    Fits 1 k p ↔ rectangle k p ⊆ square := by
  obtain ⟨hw,hh⟩ := side_pos k p
  constructor
  · rintro ⟨hx,hy,hx',hy'⟩ z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨hx.trans h₁,h₂.trans hx'⟩,hy.trans h₃,h₄.trans hy'⟩
  · intro h
    have a := h (show (p.x,p.y) ∈ rectangle k p from
      ⟨⟨le_rfl,le_add_of_nonneg_right hw.le⟩,le_rfl,le_add_of_nonneg_right hh.le⟩)
    have b := h (show (p.x+width k p,p.y+height k p) ∈ rectangle k p from
      ⟨⟨le_add_of_nonneg_right hw.le,le_rfl⟩,le_add_of_nonneg_right hh.le,le_rfl⟩)
    exact ⟨a.1.1,a.2.1,b.1.2,b.2.2⟩

theorem interior_rectangle (k : ℕ) (p : Placement) :
    interior (rectangle k p) =
      Ioo p.x (p.x+width k p) ×ˢ Ioo p.y (p.y+height k p) := by
  rw [rectangle,interior_prod_eq,interior_Icc,interior_Icc]

theorem separated_iff_disjoint (i j : ℕ) (p q : Placement) :
    Separated i j p q ↔ Disjoint (interior (rectangle i p)) (interior (rectangle j q)) := by
  rw [interior_rectangle,interior_rectangle,disjoint_left]
  constructor
  · rintro h z ⟨⟨ax,bx⟩,ay,by'⟩ ⟨⟨cx,dx⟩,cy,dy⟩
    rcases h with h|h|h|h
    · exact (lt_of_lt_of_le bx h).not_ge cx.le
    · exact (lt_of_lt_of_le dx h).not_ge ax.le
    · exact (lt_of_lt_of_le by' h).not_ge cy.le
    · exact (lt_of_lt_of_le dy h).not_ge ay.le
  · intro hd
    by_contra hn
    simp only [Separated,not_or,not_le] at hn
    obtain ⟨a,b,c,d⟩ := hn
    obtain ⟨wp,hp⟩ := side_pos i p
    obtain ⟨wq,hq⟩ := side_pos j q
    obtain ⟨x,hx,hx'⟩ := exists_between (show max p.x q.x <
      min (p.x+width i p) (q.x+width j q) from
      max_lt (lt_min (lt_add_of_pos_right _ wp) b) (lt_min a (lt_add_of_pos_right _ wq)))
    obtain ⟨y,hy,hy'⟩ := exists_between (show max p.y q.y <
      min (p.y+height i p) (q.y+height j q) from
      max_lt (lt_min (lt_add_of_pos_right _ hp) d) (lt_min c (lt_add_of_pos_right _ hq)))
    rw [max_lt_iff] at hx hy
    rw [lt_min_iff] at hx' hy'
    exact hd (a := (x,y)) ⟨⟨hx.1,hx'.1⟩,hy.1,hy'.1⟩ ⟨⟨hx.2,hx'.2⟩,hy.2,hy'.2⟩

theorem geometric_iff (p : ℕ → Placement) :
    IsPacking 1 p ↔ (∀ k, rectangle k (p k) ⊆ square) ∧
    Pairwise (fun i j => Disjoint (interior (rectangle i (p i))) (interior (rectangle j (p j)))) := by
  constructor
  · intro h
    refine ⟨fun k => (fits_iff_subset _ _).mp (h.1 k),?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact (separated_iff_disjoint _ _ _ _).mp (h.2 _ _ lt)
    · exact ((separated_iff_disjoint _ _ _ _).mp (h.2 _ _ gt)).symm
  · intro h
    exact ⟨fun k => (fits_iff_subset _ _).mpr (h.1 k),
      fun i j hij => (separated_iff_disjoint _ _ _ _).mpr (h.2 hij.ne)⟩

theorem area_nonnegative (k : ℕ) : 0 ≤ area k :=
  (mul_pos (longSide_pos k) (shortSide_pos k)).le

theorem total_area : HasSum area 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg area_nonnegative]
  simp_rw [prefix_area]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

theorem volume_interior_rectangle (k : ℕ) (p : Placement) :
    volume (interior (rectangle k p)) = ENNReal.ofReal (area k) := by
  rw [interior_rectangle, Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
    Real.volume_Ioo,add_sub_cancel_left,add_sub_cancel_left,
    ← ENNReal.ofReal_mul (side_pos k p).1.le,width_mul_height]

theorem IsPacking.uncovered_null {p : ℕ → Placement} (h : IsPacking 1 p) :
    volume (square \ ⋃ i, interior (rectangle i (p i))) = 0 := by
  have d := (geometric_iff p).mp h
  let U := ⋃ i, interior (rectangle i (p i))
  have hu : volume U = 1 := by
    unfold U
    rw [measure_iUnion d.2 (fun _ => isOpen_interior.measurableSet)]
    simp_rw [volume_interior_rectangle]
    rw [← ENNReal.ofReal_tsum_of_nonneg area_nonnegative total_area.summable,
      total_area.tsum_eq, ENNReal.ofReal_one]
  have hs : volume square = 1 := by
    rw [square,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    simp
  have hsub : U ⊆ square := iUnion_subset fun i => interior_subset.trans (d.1 i)
  have hm : MeasurableSet U := (isOpen_iUnion fun _ => isOpen_interior).measurableSet
  rw [measure_sdiff hsub hm.nullMeasurableSet (by rw [hu]; simp),hu,hs,tsub_self]

end HarmonicPacking

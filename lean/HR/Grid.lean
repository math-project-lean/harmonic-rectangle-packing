import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace HR.Grid

/-- Endpoints of a closed rectangle, allowing zero width or height. -/
structure Box where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

namespace Box

def width (b : Box) : ℝ := b.right - b.left

def height (b : Box) : ℝ := b.top - b.bottom

def area (b : Box) : ℝ := b.width * b.height

def Inside (b : Box) (X Y : ℝ) : Prop :=
  0 ≤ b.left ∧ b.left ≤ b.right ∧ b.right ≤ X ∧
    0 ≤ b.bottom ∧ b.bottom ≤ b.top ∧ b.top ≤ Y

/-- The non-strict inequalities allow rectangles to meet along their edges. -/
def Separated (a b : Box) : Prop :=
  a.right ≤ b.left ∨ b.right ≤ a.left ∨ a.top ≤ b.bottom ∨ b.top ≤ a.bottom

theorem separated_symm {a b : Box} (h : a.Separated b) : b.Separated a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

end Box

/-- The cell lengths and the dimensions of the enclosing strip. -/
structure Layout (r c : ℕ) where
  w : ℕ → ℕ → ℝ
  h : ℕ → ℕ → ℝ
  X : ℝ
  Y : ℝ

/-- The two directions of monotonicity used by the grid construction. -/
structure Valid {r c : ℕ} (g : Layout r c) : Prop where
  rows_pos : 0 < r
  cols_pos : 0 < c
  width_pos : ∀ {i j}, i < r → j < c → 0 < g.w i j
  height_pos : ∀ {i j}, i < r → j < c → 0 < g.h i j
  width_rows : ∀ {i k j}, i ≤ k → k < r → j < c → g.w k j ≤ g.w i j
  height_cols : ∀ {i j l}, i < r → j ≤ l → l < c → g.h i l ≤ g.h i j
  width_fits : (∑ j ∈ range c, g.w 0 j) ≤ g.X
  height_fits : (∑ i ∈ range r, g.h i 0) ≤ g.Y

/-- Tiles, interior gaps, left gaps, and top gaps, in that order. -/
abbrev Item (r c : ℕ) :=
  Sum (Fin r × Fin c) (Sum (Fin (r - 1) × Fin (c - 1)) (Sum (Fin r) (Fin c)))

namespace Layout

variable {r c : ℕ} (g : Layout r c)

def xCoord (i j : ℕ) : ℝ := g.X - ∑ v ∈ Ico j c, g.w i v

def yCoord (i j : ℕ) : ℝ := ∑ u ∈ range i, g.h u j

def tile (i j : ℕ) : Box :=
  ⟨g.xCoord i j, g.xCoord i (j + 1), g.yCoord i j, g.yCoord (i + 1) j⟩

/-- Interior gaps use the actual grid indices, starting at 1 on each axis. -/
def interiorGap (i j : ℕ) : Box :=
  ⟨g.xCoord (i - 1) j, g.xCoord i j, g.yCoord i j, g.yCoord i (j - 1)⟩

def leftGap (i : ℕ) : Box :=
  ⟨0, g.xCoord i 0, g.yCoord i 0, if i + 1 = r then g.Y else g.yCoord (i + 1) 0⟩

def topGap (j : ℕ) : Box :=
  ⟨g.xCoord (r - 1) j, g.xCoord (r - 1) (j + 1), g.yCoord r j, g.Y⟩

def item : Item r c → Box
  | .inl p => g.tile p.1 p.2
  | .inr (.inl p) => g.interiorGap (p.1.val + 1) (p.2.val + 1)
  | .inr (.inr (.inl i)) => g.leftGap i
  | .inr (.inr (.inr j)) => g.topGap j

@[simp] theorem item_tile (i : Fin r) (j : Fin c) :
    g.item (.inl (i, j)) = g.tile i j := rfl

@[simp] theorem item_interiorGap (i : Fin (r - 1)) (j : Fin (c - 1)) :
    g.item (.inr (.inl (i, j))) = g.interiorGap (i.val + 1) (j.val + 1) := rfl

@[simp] theorem item_leftGap (i : Fin r) :
    g.item (.inr (.inr (.inl i))) = g.leftGap i := rfl

@[simp] theorem item_topGap (j : Fin c) :
    g.item (.inr (.inr (.inr j))) = g.topGap j := rfl

@[simp] theorem xCoord_end (i : ℕ) : g.xCoord i c = g.X := by
  simp [xCoord]

@[simp] theorem yCoord_zero (j : ℕ) : g.yCoord 0 j = 0 := by
  simp [yCoord]

theorem xCoord_step (i j : ℕ) (hj : j < c) :
    g.xCoord i (j + 1) - g.xCoord i j = g.w i j := by
  unfold xCoord
  rw [sum_eq_sum_Ico_succ_bot hj]
  ring

theorem yCoord_step (i j : ℕ) :
    g.yCoord (i + 1) j - g.yCoord i j = g.h i j := by
  simp only [yCoord, sum_range_succ]
  ring

theorem tile_width (i j : ℕ) (hj : j < c) : (g.tile i j).width = g.w i j :=
  g.xCoord_step i j hj

theorem tile_height (i j : ℕ) : (g.tile i j).height = g.h i j :=
  g.yCoord_step i j

theorem xCoord_mono_row (v : Valid g) {i k j : ℕ} (hik : i ≤ k) (hk : k < r) :
    g.xCoord i j ≤ g.xCoord k j := by
  unfold xCoord
  apply sub_le_sub_left
  exact sum_le_sum fun a ha => v.width_rows hik hk (mem_Ico.mp ha).2

theorem xCoord_mono_col (v : Valid g) {i j l : ℕ} (hi : i < r) (hjl : j ≤ l) :
    g.xCoord i j ≤ g.xCoord i l := by
  unfold xCoord
  apply sub_le_sub_left
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_Ico.mpr ⟨hjl.trans (mem_Ico.mp ha).1, (mem_Ico.mp ha).2⟩
  · intro a ha _
    exact (v.width_pos hi (mem_Ico.mp ha).2).le

theorem yCoord_mono_row (v : Valid g) {i k j : ℕ} (hik : i ≤ k) (hk : k ≤ r)
    (hj : j < c) : g.yCoord i j ≤ g.yCoord k j := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp ha) hik)
  · intro a ha _
    exact (v.height_pos (lt_of_lt_of_le (mem_range.mp ha) hk) hj).le

theorem yCoord_antitone_col (v : Valid g) {i j l : ℕ} (hi : i ≤ r) (hjl : j ≤ l)
    (hl : l < c) : g.yCoord i l ≤ g.yCoord i j := by
  exact sum_le_sum fun a ha => v.height_cols (lt_of_lt_of_le (mem_range.mp ha) hi) hjl hl

private theorem xCoord_nonneg (v : Valid g) {i j : ℕ} (hi : i < r) :
    0 ≤ g.xCoord i j := by
  have hx : 0 ≤ g.xCoord 0 0 := by
    apply sub_nonneg.mpr
    simpa [Nat.Ico_zero_eq_range] using v.width_fits
  exact hx.trans ((g.xCoord_mono_row v (Nat.zero_le i) hi).trans
    (g.xCoord_mono_col v hi (Nat.zero_le j)))

private theorem xCoord_le_width (v : Valid g) {i j : ℕ} (hi : i < r) (hj : j ≤ c) :
    g.xCoord i j ≤ g.X := by
  simpa only [xCoord_end] using g.xCoord_mono_col v hi hj

private theorem yCoord_nonneg (v : Valid g) {i j : ℕ} (hi : i ≤ r) (hj : j < c) :
    0 ≤ g.yCoord i j := by
  simpa only [yCoord_zero] using g.yCoord_mono_row v (Nat.zero_le i) hi hj

private theorem yCoord_le_height (v : Valid g) {i j : ℕ} (hi : i ≤ r) (hj : j < c) :
    g.yCoord i j ≤ g.Y :=
  ((g.yCoord_mono_row v hi le_rfl hj).trans
    (g.yCoord_antitone_col v le_rfl (Nat.zero_le j) hj)).trans v.height_fits

theorem tile_inside (v : Valid g) {i j : ℕ} (hi : i < r) (hj : j < c) :
    (g.tile i j).Inside g.X g.Y :=
  ⟨g.xCoord_nonneg v hi, g.xCoord_mono_col v hi (Nat.le_succ j),
    g.xCoord_le_width v hi (by omega), g.yCoord_nonneg v (by omega) hj,
    g.yCoord_mono_row v (Nat.le_succ i) (by omega) hj, g.yCoord_le_height v (by omega) hj⟩

theorem interiorGap_inside (v : Valid g) {i j : ℕ} (hi₀ : 0 < i) (hi : i < r)
    (hj₀ : 0 < j) (hj : j < c) : (g.interiorGap i j).Inside g.X g.Y := by
  refine ⟨g.xCoord_nonneg v (by omega), g.xCoord_mono_row v (by omega) hi,
    g.xCoord_le_width v hi hj.le, g.yCoord_nonneg v hi.le hj,
    g.yCoord_antitone_col v hi.le (by omega) hj, g.yCoord_le_height v hi.le (by omega)⟩

theorem leftGap_inside (v : Valid g) {i : ℕ} (hi : i < r) :
    (g.leftGap i).Inside g.X g.Y := by
  refine ⟨le_rfl, g.xCoord_nonneg v hi, g.xCoord_le_width v hi (Nat.zero_le c),
    g.yCoord_nonneg v hi.le v.cols_pos, ?_, ?_⟩
  · change g.yCoord i 0 ≤ if i + 1 = r then g.Y else g.yCoord (i + 1) 0
    split
    · exact g.yCoord_le_height v hi.le v.cols_pos
    · exact g.yCoord_mono_row v (Nat.le_succ i) (by omega) v.cols_pos
  · change (if i + 1 = r then g.Y else g.yCoord (i + 1) 0) ≤ g.Y
    split
    · exact le_rfl
    · exact g.yCoord_le_height v (by omega) v.cols_pos

theorem topGap_inside (v : Valid g) {j : ℕ} (hj : j < c) :
    (g.topGap j).Inside g.X g.Y := by
  have hr := v.rows_pos
  have hlast : r - 1 < r := by omega
  exact ⟨g.xCoord_nonneg v hlast, g.xCoord_mono_col v hlast (Nat.le_succ j),
    g.xCoord_le_width v hlast (by omega), g.yCoord_nonneg v le_rfl hj,
    g.yCoord_le_height v le_rfl hj, le_rfl⟩

theorem item_inside (v : Valid g) (a : Item r c) : (g.item a).Inside g.X g.Y := by
  rcases a with ⟨i, j⟩ | ⟨i, j⟩ | i | j
  · exact g.tile_inside v i.isLt j.isLt
  · have hi := i.isLt
    have hj := j.isLt
    exact g.interiorGap_inside v (by omega) (by omega) (by omega) (by omega)
  · exact g.leftGap_inside v i.isLt
  · exact g.topGap_inside v j.isLt

theorem item_width_nonneg (v : Valid g) (a : Item r c) : 0 ≤ (g.item a).width :=
  sub_nonneg.mpr (g.item_inside v a).2.1

theorem item_height_nonneg (v : Valid g) (a : Item r c) : 0 ≤ (g.item a).height :=
  sub_nonneg.mpr (g.item_inside v a).2.2.2.2.1


/-- The left gap has slot 0 and the tile in column j has slot j + 1. -/
private def bandLeft (i p : ℕ) : ℝ :=
  if p = 0 then 0 else g.xCoord i (p - 1)

private def bandBox (i p : ℕ) : Box :=
  ⟨g.bandLeft i p, g.xCoord i p, g.yCoord i (p - 1),
    if p = 0 ∧ i + 1 = r then g.Y else g.yCoord (i + 1) (p - 1)⟩

private theorem bandBox_zero (i : ℕ) : g.bandBox i 0 = g.leftGap i := by
  simp [bandBox, bandLeft, leftGap]

private theorem bandBox_succ (i j : ℕ) : g.bandBox i (j + 1) = g.tile i j := by
  simp [bandBox, bandLeft, tile]

private theorem xCoord_compare (v : Valid g) {i k p q : ℕ} (hik : i ≤ k) (hk : k < r)
    (hpq : p ≤ q) : g.xCoord i p ≤ g.xCoord k q :=
  (g.xCoord_mono_row v hik hk).trans (g.xCoord_mono_col v hk hpq)

private theorem yCoord_compare (v : Valid g) {i k p q : ℕ} (hik : i ≤ k) (hk : k ≤ r)
    (hp : p < c) (hqp : q ≤ p) : g.yCoord i p ≤ g.yCoord k q :=
  (g.yCoord_mono_row v hik hk hp).trans (g.yCoord_antitone_col v hk hqp hp)

private theorem right_le_bandLeft (v : Valid g) {i k p q : ℕ} (hik : i ≤ k) (hk : k < r)
    (hpq : p < q) : g.xCoord i p ≤ g.bandLeft k q := by
  simp only [bandLeft, ite_eq_right (show q ≠ 0 by omega)]
  exact g.xCoord_compare v hik hk (by omega)

private theorem separated_of_left_or_below {a b : Box}
    (h : a.right ≤ b.left ∨ a.top ≤ b.bottom) : a.Separated b := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

/--
Compare a band box with an item starting at band slot q. Its starting height may
be taken from a later row, which also handles the top cap.
-/
private theorem band_before (v : Valid g) {i p k q m : ℕ}
    (hik : i ≤ k) (hk : k < r) (hp : p ≤ c) (him : i + 1 ≤ m) (hm : m ≤ r)
    (hcap : i + 1 ≠ r ∨ 0 < q) :
    (g.bandBox i p).right ≤ g.bandLeft k q ∨
      (g.bandBox i p).top ≤ g.yCoord m (q - 1) := by
  by_cases hpq : p < q
  · exact Or.inl (g.right_le_bandLeft v hik hk hpq)
  · refine Or.inr ?_
    have hregular : ¬(p = 0 ∧ i + 1 = r) := by
      intro ⟨hp0, hilast⟩
      rcases hcap with h | h
      · exact h hilast
      · omega
    have hc := v.cols_pos
    simp only [bandBox, ite_eq_right hregular]
    exact g.yCoord_compare v him hm (by omega) (by omega)

private theorem band_before_shift (v : Valid g) {i p k j : ℕ}
    (hik : i < k) (hk : k < r) (hp : p ≤ c) :
    (g.bandBox i p).Separated (g.interiorGap k j) := by
  apply separated_of_left_or_below
  by_cases hpj : p ≤ j
  · exact Or.inl (g.xCoord_compare v (by omega) (by omega) hpj)
  · refine Or.inr ?_
    have hregular : ¬(p = 0 ∧ i + 1 = r) := by omega
    have hc := v.cols_pos
    simp only [bandBox, interiorGap, ite_eq_right hregular]
    exact g.yCoord_compare v (by omega) hk.le (by omega) (by omega)

/-- Compare a shift gap with the start of a later band or of the top cap. -/
private theorem shift_before (v : Valid g) {i j k q m : ℕ}
    (hik : i ≤ k) (hk : k < r) (him : i ≤ m) (hm : m ≤ r) (hj : j < c) :
    (g.interiorGap i j).right ≤ g.bandLeft k q ∨
      (g.interiorGap i j).top ≤ g.yCoord m (q - 1) := by
  by_cases hjq : j < q
  · exact Or.inl (g.right_le_bandLeft v hik hk hjq)
  · exact Or.inr (g.yCoord_compare v him hm (by omega) (by omega))

private theorem shift_row_before (v : Valid g) {i j k l : ℕ}
    (hik : i < k) (hk : k < r) (hj : j < c) :
    (g.interiorGap i j).Separated (g.interiorGap k l) := by
  apply separated_of_left_or_below
  by_cases hjl : j ≤ l
  · exact Or.inl (g.xCoord_compare v (by omega) (by omega) hjl)
  · exact Or.inr (g.yCoord_compare v hik.le hk.le (by omega) (by omega))

private abbrev PhaseItem (r c : ℕ) :=
  Sum (Fin r × Fin (c + 1)) (Sum (Fin (r - 1) × Fin (c - 1)) (Fin c))

private def phaseIndex : Item r c → PhaseItem r c
  | .inl (i, j) => .inl (i, j.succ)
  | .inr (.inl s) => .inr (.inl s)
  | .inr (.inr (.inl i)) => .inl (i, 0)
  | .inr (.inr (.inr j)) => .inr (.inr j)

private theorem phaseIndex_injective : Function.Injective (@phaseIndex r c) := by
  intro a b h
  rcases a with ⟨i, j⟩ | s | i | j <;> rcases b with ⟨k, l⟩ | t | k | l <;>
    simp [phaseIndex, Fin.ext_iff] at h ⊢ <;> omega

private def phaseBox : PhaseItem r c → Box
  | .inl (i, p) => g.bandBox i p
  | .inr (.inl p) => g.interiorGap (p.1.val + 1) (p.2.val + 1)
  | .inr (.inr j) => g.topGap j

private theorem phaseBox_phaseIndex (a : Item r c) : g.phaseBox (phaseIndex a) = g.item a := by
  rcases a with ⟨i, j⟩ | s | i | j
  · exact g.bandBox_succ i j
  · rfl
  · exact g.bandBox_zero i
  · rfl

private theorem band_boxes_separated (v : Valid g) (i k : Fin r) (p q : Fin (c + 1))
    (hne : (i, p) ≠ (k, q)) : (g.bandBox i p).Separated (g.bandBox k q) := by
  have hi := i.isLt
  have hk := k.isLt
  have hp := p.isLt
  have hq := q.isLt
  rcases lt_trichotomy i.val k.val with h | h | h
  · exact separated_of_left_or_below
      (g.band_before v h.le hk (by omega) (by omega) hk.le (Or.inl (by omega)))
  · have hik : i = k := Fin.ext h
    subst k
    have hpq : p.val ≠ q.val := fun h => hne (Prod.ext rfl (Fin.ext h))
    rcases lt_or_gt_of_ne hpq with h | h
    · exact Or.inl (g.right_le_bandLeft v le_rfl hi h)
    · exact Or.inr (Or.inl (g.right_le_bandLeft v le_rfl hi h))
  · exact Box.separated_symm (separated_of_left_or_below
      (g.band_before v h.le hi (by omega) (by omega) hi.le (Or.inl (by omega))))

private theorem band_shift_separated (v : Valid g) (i : Fin r) (p : Fin (c + 1))
    (s : Fin (r - 1)) (j : Fin (c - 1)) :
    (g.bandBox i p).Separated (g.interiorGap (s.val + 1) (j.val + 1)) := by
  have hi := i.isLt
  have hp := p.isLt
  have hs := s.isLt
  have hj := j.isLt
  by_cases h : i.val < s.val + 1
  · exact g.band_before_shift v h (by omega) (by omega)
  · exact Box.separated_symm (separated_of_left_or_below
      (g.shift_before v (by omega) hi (by omega) hi.le (by omega)))

private theorem shift_boxes_separated (v : Valid g) (s t : Fin (r - 1))
    (j l : Fin (c - 1)) (hne : (s, j) ≠ (t, l)) :
    (g.interiorGap (s.val + 1) (j.val + 1)).Separated (g.interiorGap (t.val + 1) (l.val + 1)) := by
  have hs := s.isLt
  have ht := t.isLt
  have hj := j.isLt
  have hl := l.isLt
  rcases lt_trichotomy s.val t.val with h | h | h
  · exact g.shift_row_before v (by omega) (by omega) (by omega)
  · have hst : s = t := Fin.ext h
    subst t
    have hjl : j.val ≠ l.val := fun h => hne (Prod.ext rfl (Fin.ext h))
    rcases lt_or_gt_of_ne hjl with h | h
    · exact Or.inr (Or.inr (Or.inr (g.yCoord_antitone_col v (by omega) (by omega) (by omega))))
    · exact Or.inr (Or.inr (Or.inl (g.yCoord_antitone_col v (by omega) (by omega) (by omega))))
  · exact Box.separated_symm (g.shift_row_before v (by omega) (by omega) (by omega))

private theorem band_top_separated (v : Valid g) (i : Fin r) (p : Fin (c + 1)) (j : Fin c) :
    (g.bandBox i p).Separated (g.topGap j) := by
  have hr := v.rows_pos
  have hi := i.isLt
  have hp := p.isLt
  have h := g.band_before v (i := i.val) (p := p.val) (k := r - 1) (q := j.val + 1)
    (m := r) (by omega) (by omega) (by omega) (by omega) le_rfl (Or.inr (by omega))
  apply separated_of_left_or_below
  simpa [bandLeft, topGap] using h

private theorem shift_top_separated (v : Valid g) (s : Fin (r - 1)) (l : Fin (c - 1))
    (j : Fin c) : (g.interiorGap (s.val + 1) (l.val + 1)).Separated (g.topGap j) := by
  have hr := v.rows_pos
  have hs := s.isLt
  have hl := l.isLt
  have h := g.shift_before v (i := s.val + 1) (j := l.val + 1) (k := r - 1)
    (q := j.val + 1) (m := r) (by omega) (by omega) (by omega) le_rfl (by omega)
  apply separated_of_left_or_below
  simpa [bandLeft, topGap] using h

private theorem top_boxes_separated (v : Valid g) (j l : Fin c) (hne : j ≠ l) :
    (g.topGap j).Separated (g.topGap l) := by
  have hr := v.rows_pos
  have hjl : j.val ≠ l.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hjl with h | h
  · exact Or.inl (g.xCoord_mono_col v (by omega) (by omega))
  · exact Or.inr (Or.inl (g.xCoord_mono_col v (by omega) (by omega)))

private theorem phase_separated (v : Valid g) (a b : PhaseItem r c) (hne : a ≠ b) :
    (g.phaseBox a).Separated (g.phaseBox b) := by
  rcases a with ⟨i, p⟩ | ⟨s, j⟩ | j <;> rcases b with ⟨k, q⟩ | ⟨t, l⟩ | l
  · exact g.band_boxes_separated v i k p q (fun h => hne (congrArg Sum.inl h))
  · exact g.band_shift_separated v i p t l
  · exact g.band_top_separated v i p l
  · exact Box.separated_symm (g.band_shift_separated v k q s j)
  · exact g.shift_boxes_separated v s t j l (fun h => hne (congrArg (fun a => (Sum.inr (Sum.inl a) : PhaseItem r c)) h))
  · exact g.shift_top_separated v s j l
  · exact Box.separated_symm (g.band_top_separated v k q j)
  · exact Box.separated_symm (g.shift_top_separated v t l j)
  · exact g.top_boxes_separated v j l (fun h => hne (congrArg (fun a => (Sum.inr (Sum.inr a) : PhaseItem r c)) h))

/-- Distinct registered rectangles are separated in at least one axis. -/
theorem item_separated (v : Valid g) {a b : Item r c} (hne : a ≠ b) :
    (g.item a).Separated (g.item b) := by
  simpa only [phaseBox_phaseIndex] using
    g.phase_separated v (phaseIndex a) (phaseIndex b) (fun h => hne (phaseIndex_injective h))


/-- Area below the staircase with edges from row a and heights from row i. -/
private def stairArea (a i : ℕ) : ℝ :=
  g.xCoord a 0 * g.yCoord i 0 +
    ∑ j ∈ range c, (g.xCoord a (j + 1) - g.xCoord a j) * g.yCoord i j

/-- Summation by parts for the endpoint coordinates of a finite staircase. -/
private theorem sum_left_differences (b z : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (b (j + 1) - b j) * z j) =
      b (n + 1) * z n - b 0 * z 0 + ∑ j ∈ range n, b (j + 1) * (z j - z (j + 1)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

private theorem stairArea_reindex (hc : 0 < c) (a i : ℕ) :
    g.stairArea a i = g.X * g.yCoord i (c - 1) +
      ∑ j ∈ range (c - 1), g.xCoord a (j + 1) * (g.yCoord i j - g.yCoord i (j + 1)) := by
  have hc' : c - 1 + 1 = c := by omega
  have h := sum_left_differences (g.xCoord a) (g.yCoord i) (c - 1)
  rw [hc', xCoord_end] at h
  rw [stairArea, h]
  ring

private def shiftArea (i : ℕ) : ℝ :=
  ∑ j ∈ range (c - 1), (g.interiorGap i (j + 1)).area

private theorem shift_area_eq (hc : 0 < c) (i : ℕ) :
    g.shiftArea i = g.stairArea i i - g.stairArea (i - 1) i := by
  have hsum : g.shiftArea i =
      (∑ j ∈ range (c - 1), g.xCoord i (j + 1) * (g.yCoord i j - g.yCoord i (j + 1))) -
        ∑ j ∈ range (c - 1), g.xCoord (i - 1) (j + 1) * (g.yCoord i j - g.yCoord i (j + 1)) := by
    unfold shiftArea
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [interiorGap, Box.area, Box.width, Box.height, Nat.add_sub_cancel]
    ring
  rw [hsum, g.stairArea_reindex hc, g.stairArea_reindex hc]
  ring

private def ordinaryLeftArea (i : ℕ) : ℝ :=
  g.xCoord i 0 * (g.yCoord (i + 1) 0 - g.yCoord i 0)

private def rowArea (i : ℕ) : ℝ :=
  (∑ j ∈ range c, (g.tile i j).area) + g.ordinaryLeftArea i

private theorem row_area_eq (i : ℕ) :
    g.rowArea i = g.stairArea i (i + 1) - g.stairArea i i := by
  unfold rowArea ordinaryLeftArea stairArea
  have hsum :
      (∑ j ∈ range c, (g.tile i j).area) =
        (∑ j ∈ range c, (g.xCoord i (j + 1) - g.xCoord i j) * g.yCoord (i + 1) j) -
          ∑ j ∈ range c, (g.xCoord i (j + 1) - g.xCoord i j) * g.yCoord i j := by
    simp only [tile, Box.area, Box.width, Box.height, mul_sub, sum_sub_distrib]
  rw [hsum]
  ring

private theorem sum_shift_areas (v : Valid g) :
    (∑ i ∈ range r, g.shiftArea i) = ∑ i ∈ range (r - 1), g.shiftArea (i + 1) := by
  have hr := v.rows_pos
  have hr' : r - 1 + 1 = r := by omega
  have hz : g.shiftArea 0 = 0 := by
    simp [shiftArea, interiorGap, Box.area, Box.width]
  calc
    _ = ∑ i ∈ range (r - 1 + 1), g.shiftArea i :=
      congrArg (fun n => ∑ i ∈ range n, g.shiftArea i) hr'.symm
    _ = (∑ i ∈ range (r - 1), g.shiftArea (i + 1)) + g.shiftArea 0 :=
      sum_range_succ' g.shiftArea (r - 1)
    _ = _ := by rw [hz, add_zero]

private theorem body_area (v : Valid g) :
    (∑ i ∈ range r, g.rowArea i) + (∑ i ∈ range (r - 1), g.shiftArea (i + 1)) =
      g.stairArea (r - 1) r := by
  rw [← g.sum_shift_areas v, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ range r, (g.stairArea ((i + 1) - 1) (i + 1) - g.stairArea (i - 1) i) := by
      apply sum_congr rfl
      intro i _
      rw [g.row_area_eq, g.shift_area_eq v.cols_pos]
      simp only [Nat.add_sub_cancel]
      ring
    _ = _ := by
      rw [sum_range_sub (fun i => g.stairArea (i - 1) i) r]
      simp [stairArea]

private def leftCapArea : ℝ :=
  g.xCoord (r - 1) 0 * (g.Y - g.yCoord r 0)

private theorem left_gap_area (i : ℕ) :
    (g.leftGap i).area = g.ordinaryLeftArea i + (if i + 1 = r then g.leftCapArea else 0) := by
  by_cases hi : i + 1 = r
  · have hilast : r - 1 = i := by omega
    simp only [leftGap, ordinaryLeftArea, leftCapArea, Box.area, Box.width, Box.height, hi,
      ite_true, sub_zero, hilast]
    ring
  · simp [leftGap, ordinaryLeftArea, Box.area, Box.width, Box.height, hi]

private theorem sum_left_gap_areas (v : Valid g) :
    (∑ i ∈ range r, (g.leftGap i).area) =
      (∑ i ∈ range r, g.ordinaryLeftArea i) + g.leftCapArea := by
  have hr := v.rows_pos
  have hcap : (∑ i ∈ range r, if i + 1 = r then g.leftCapArea else 0) = g.leftCapArea := by
    calc
      _ = (if (r - 1) + 1 = r then g.leftCapArea else 0) := by
        apply sum_eq_single (r - 1)
        · intro i _ hi
          have h : i + 1 ≠ r := by omega
          simp [h]
        · intro h
          exact (h (mem_range.mpr (by omega))).elim
      _ = _ := by
        have h : r - 1 + 1 = r := by omega
        simp [h]
  simp only [g.left_gap_area, sum_add_distrib, hcap]

private theorem cap_area :
    g.leftCapArea + (∑ j ∈ range c, (g.topGap j).area) =
      g.X * g.Y - g.stairArea (r - 1) r := by
  have htop :
      (∑ j ∈ range c, (g.topGap j).area) =
        (∑ j ∈ range c, (g.xCoord (r - 1) (j + 1) - g.xCoord (r - 1) j) * g.Y) -
          ∑ j ∈ range c, (g.xCoord (r - 1) (j + 1) - g.xCoord (r - 1) j) * g.yCoord r j := by
    simp only [topGap, Box.area, Box.width, Box.height, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_range_sub (g.xCoord (r - 1)) c, xCoord_end] at htop
  rw [htop, stairArea, leftCapArea]
  ring

private theorem sum_fin_product_eq_sum_range (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p : Fin m × Fin n, f p.1 p.2) = ∑ i ∈ range m, ∑ j ∈ range n, f i j := by
  calc
    _ = ∑ i : Fin m, ∑ j : Fin n, f i j := Fintype.sum_prod_type _
    _ = ∑ i : Fin m, ∑ j ∈ range n, f i j :=
      sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (f i) n)
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f i j) m

/-- The total area of all tiles and all three kinds of gaps is the strip area. -/
theorem sum_item_area (v : Valid g) : (∑ a : Item r c, (g.item a).area) = g.X * g.Y := by
  calc
    _ = ((∑ i ∈ range r, g.rowArea i) + (∑ i ∈ range (r - 1), g.shiftArea (i + 1))) +
        (g.leftCapArea + ∑ j ∈ range c, (g.topGap j).area) := by
      simp only [Item, Fintype.sum_sum_type, item]
      rw [sum_fin_product_eq_sum_range r c (fun i j => (g.tile i j).area),
        sum_fin_product_eq_sum_range (r - 1) (c - 1)
          (fun i j => (g.interiorGap (i + 1) (j + 1)).area),
        Fin.sum_univ_eq_sum_range (fun i => (g.leftGap i).area) r,
        Fin.sum_univ_eq_sum_range (fun j => (g.topGap j).area) c]
      rw [g.sum_left_gap_areas v]
      simp only [rowArea, shiftArea, sum_add_distrib]
      ring
    _ = _ := by
      rw [g.body_area v, g.cap_area]
      ring

/-- The grid construction gives a finite area partition of the strip. -/
theorem partition (v : Valid g) :
    (∀ a : Item r c, (g.item a).Inside g.X g.Y ∧
      0 ≤ (g.item a).width ∧ 0 ≤ (g.item a).height) ∧
    (∀ a b : Item r c, a ≠ b → (g.item a).Separated (g.item b)) ∧
    (∑ a : Item r c, (g.item a).area) = g.X * g.Y :=
  ⟨fun a => ⟨g.item_inside v a, g.item_width_nonneg v a, g.item_height_nonneg v a⟩,
    fun _ _ h => g.item_separated v h, g.sum_item_area v⟩

end Layout
end HR.Grid


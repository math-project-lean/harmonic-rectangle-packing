import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Harmonic rectangle packing: definitions and elementary facts

Index `k : ℕ` denotes the rectangle numbered `n = k + 1` in the question.
The existence of a packing of the entire sequence is NOT proved here.
The four separation inequalities allow boundary contact.
-/

namespace HarmonicPacking

noncomputable section

def longSide (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
def shortSide (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
def area (k : ℕ) : ℝ := longSide k * shortSide k

structure Placement where
  x : ℝ
  y : ℝ
  rotated : Bool

def width (k : ℕ) (p : Placement) : ℝ :=
  if p.rotated then shortSide k else longSide k

def height (k : ℕ) (p : Placement) : ℝ :=
  if p.rotated then longSide k else shortSide k

def Fits (s : ℝ) (k : ℕ) (p : Placement) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + width k p ≤ s ∧ p.y + height k p ≤ s

/-- Positive axis-aligned rectangles have disjoint interiors exactly when
one of these four inequalities holds. The geometric equivalence itself
has not yet been formalized in this file. -/
def Separated (i j : ℕ) (p q : Placement) : Prop :=
  p.x + width i p ≤ q.x ∨ q.x + width j q ≤ p.x ∨
  p.y + height i p ≤ q.y ∨ q.y + height j q ≤ p.y

def IsPacking (s : ℝ) (p : ℕ → Placement) : Prop :=
  (∀ k, Fits s k (p k)) ∧ (∀ i j, i < j → Separated i j (p i) (p j))

def IsPrefixPacking (s : ℝ) (N : ℕ) (p : ℕ → Placement) : Prop :=
  (∀ k, k < N → Fits s k (p k)) ∧
  (∀ i j, i < j → j < N → Separated i j (p i) (p j))

def Packable (s : ℝ) : Prop := ∃ p, IsPacking s p
def PrefixPackable (s : ℝ) (N : ℕ) : Prop := ∃ p, IsPrefixPacking s N p

/-- This names the research question; it is not an assertion or an axiom. -/
def UnitSquareQuestion : Prop := Packable 1

theorem longSide_pos (k : ℕ) : 0 < longSide k := by
  unfold longSide
  positivity

theorem shortSide_pos (k : ℕ) : 0 < shortSide k := by
  unfold shortSide
  positivity

theorem width_mul_height (k : ℕ) (p : Placement) :
    width k p * height k p = area k := by
  cases p with
  | mk x y r =>
    cases r <;> simp [width, height, area, mul_comm]

theorem area_telescope (k : ℕ) :
    area k = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  unfold area longSide shortSide
  field_simp
  ring

/-- The first N rectangles, numbered 1 through N, have this total area. -/
theorem prefix_area (N : ℕ) :
    ∑ k ∈ Finset.range N, area k = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, area_telescope]
    push_cast
    ring

theorem remaining_area (N : ℕ) :
    1 - ∑ k ∈ Finset.range N, area k = 1 / ((N : ℝ) + 1) := by
  rw [prefix_area]
  ring

theorem packable_implies_prefix (s : ℝ) (h : Packable s) (N : ℕ) :
    PrefixPackable s N := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, ⟨fun k _ => hp.1 k, fun i j hij _ => hp.2 i j hij⟩⟩

theorem prefix_mono (s : ℝ) {M N : ℕ} (hMN : M ≤ N)
    (h : PrefixPackable s N) : PrefixPackable s M := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, ⟨fun k hk => hp.1 k (lt_of_lt_of_le hk hMN),
    fun i j hij hj => hp.2 i j hij (lt_of_lt_of_le hj hMN)⟩⟩

end

end HarmonicPacking

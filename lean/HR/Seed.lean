import HR.Bins
import HR.Partition
import Mathlib.Analysis.Real.Sqrt

/-! Interface between the finite construction and extension.
The input reservoir is already rotated to put its shorter side along
the w-axis. A bound on row ends is charged only once. -/
noncomputable section
namespace HR
open Finset

def startTiles := (Ico 1 M).val.map tile

def endLimit (r : Box) := r.w - (quota r : ℝ) * b (bin r.h + 20)
def startR (r : Box) := max r.h (endLimit r)
def startS (r : Box) := min r.h (endLimit r)
def longSum (R : Multiset Box) := (R.map Box.w).sum
def shortSum (R : Multiset Box) := (R.map Box.h).sum
def initialOrd (r : Box) := Row r ∧ 60.4*T/J < r.h

structure ReservoirInput (P : Box) : Prop where
  min_x : 0.4 * Real.sqrt T ≤ P.w
  order : P.w ≤ P.h
  max_y : P.h ≤ 2 * Real.sqrt T
  area : P.w * P.h ≤ 0.55 * T

structure Seed (P : Box) (A E : Multiset Box) : Prop where
  fit : Part {sq} (startTiles + {P} + A + E)
  reservoir : ReservoirInput P
  ordinary : ∀ r ∈ A, initialOrd r
  initialLoad : ∀ l : ℕ, J ≤ l → load l A ≤ 0.87
  auxiliary : ∀ e ∈ E, Row e
  rBudget : longSum E + (A.map startR).sum ≤ 0.010
  sBudget : shortSum E + (A.map startS).sum ≤ 0.006

def Root (i : ℕ) (e : Box) := 0 < e.h ∧ e.h ≤ e.w ∧ e.h ≤ qTop i
def remWidth (r : Box) := r.w - (quota r : ℝ)*r.h
def pot (l : ℕ) (e : Box) :=
  if x l ≤ e.h then 2.55 * e.w + 1.90 * e.h else 0
def debt (l : ℕ) (r : Box) :=
  if x l ≤ r.h then 2.55*r.h + 1.90*remWidth r + (2.55+1.90)*0.00135*r.w else 0
def potentials (l : ℕ) (E : Multiset Box) := (E.map (pot l)).sum
def debts (l : ℕ) (R : Multiset Box) := (R.map (debt l)).sum
def widthErr (i : ℕ) :=
  8 * 16 * 20 / 48 * (1 + 15 / (J:ℝ)) / 0.493 * B / (q i:ℝ)^2
def heightErr (i : ℕ) :=
  8 * (2.55 + 1.90) * B / (2 * ((q i:ℝ) - 1)^2)
def splitErr (i : ℕ) := widthErr i + heightErr i

end HR

import HR.Account
import HR.Seed

/-! The same bin cut on rows, the two kinds of label placements, and
the resulting gaps. These are occurrence multisets throughout. -/
noncomputable section
namespace HR
open Finset

def past (j : ℕ) (R : Multiset Box) := R.filter fun r => bin r.h < j
def now (j : ℕ) (R : Multiset Box) := R.filter fun r => bin r.h = j
def future (j : ℕ) (R : Multiset Box) := R.filter fun r => j ≤ bin r.h
def early (i : ℕ) (R : Multiset Box) := R.filter fun r => phaseRank (bin r.h) < i
def due (i : ℕ) (R : Multiset Box) := R.filter fun r => phaseRank (bin r.h) = i
def usedH (j : ℕ) (H : Multiset Hit) := H.filter fun h => bin h.1.h < j
def usedS (j : ℕ) (S : Multiset Spare) := S.filter fun a => mainBin a < j
def stepH (j : ℕ) (H : Multiset Hit) := H.filter fun h => bin h.1.h = j
def stepS (j : ℕ) (S : Multiset Spare) := S.filter fun a => mainBin a = j
def used (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :=
  (usedH j H).map Prod.snd + (usedS j S).map Prod.fst
def played (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :=
  (Ico 1 M).val + used j H S
def emitted (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :=
  (usedH j H).map hitsGap + (usedS j S).map spareGap
def mainList (j : ℕ) (S : Multiset Spare) := (stepS j S).map Prod.fst

def allRows (A G D : Multiset Box) := A+G+D

def ApprovedEnd (r e : Box) : Prop :=
  0 < e.h ∧ e.h ≤ e.w ∧ e.h ≤ r.h ∧
  e.w ≤ startR r ∧ e.h ≤ startS r ∧
  e.w ≤ r.h + (60 / (bin r.h:ℝ))*r.w ∧
  ∀ l : ℕ, pot l e ≤ debt l r

end HR

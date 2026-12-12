import HR.Bins

/-! Public types for the two assignments. Every multiset entry is one
occurrence, so even slots in two geometrically identical rows are counted. -/
noncomputable section
namespace HR
open Finset

def tbin (n : ℕ) := bin (tile n).h
def gapCost (H : ℝ) (n l : ℕ) : ℝ :=
  if bin (H - (tile n).h) = l then (tile n).w else 0
def mainHt (n : ℕ) (d : Fin 16) := b (tbin n - (d.val+4))
def Dcost (n l : ℕ) := (∑ d : Fin 16, gapCost (mainHt n d) n l) / 16

abbrev Pool := Finset ℕ
abbrev Offer := Box × Pool
abbrev Hit := Box × ℕ
abbrev Spare := ℕ × Fin 16

def meanDelta (a : Offer) (l : ℕ) :=
  (∑ n ∈ a.2, (gapCost a.1.h n l - Dcost n l)) / (a.2.card : ℝ)
def groupBill (A : Multiset Offer) (l : ℕ) := (A.map fun a => meanDelta a l).sum
def baseBill (N : Finset ℕ) (l : ℕ) := ∑ n ∈ N, Dcost n l
def hitBill (H : Multiset Hit) (l : ℕ) :=
  (H.map fun a => gapCost a.1.h a.2 l).sum
def spareBill (S : Multiset Spare) (l : ℕ) :=
  (S.map fun a => gapCost (mainHt a.1 a.2) a.1 l).sum
def slotSet (r : Box) := choices (bin r.h)
def slots (R : Multiset Box) := (R.map fun r => Multiset.replicate (quota r) r).sum
def slotBill (R : Multiset Box) (l : ℕ) :=
  (R.map fun r => meanDelta (r,slotSet r) l).sum
def pressure (R : Multiset Box) (n : ℕ) :=
  (R.map fun r => if n ∈ slotSet r then 1 / ((slotSet r).card : ℝ) else 0).sum
def hitsGap (h : Hit) := above h.1.h h.2
def mainBin (a : Spare) := tbin a.1 - (a.2.val + 4)
def spareGap (a : Spare) := above (mainHt a.1 a.2) a.1

end HR

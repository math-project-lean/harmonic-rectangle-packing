import HR.Scan
import HR.CoreGrid

/-! Hints control only the ordering and the dimensions of a candidate grid.
The strip is made at the lower endpoint of its computed interval. -/
namespace HR.Fixed

def gridStep (P : Rect) (s : Store) (p : Array Nat) (r c : Nat) (Y : Side) :
    Option (Rect × Store × Array Nat) :=
  let ns := p.extract 0 (r*c)
  if Y.lo ≤ Y.hi ∧ Y.hi ≤ P.w.lo ∧ GridFixed.Fast.fit r c ns P.h Y = true then
    let s' := GridFixed.Fast.run Store.log s r c ns P.h Y
    some (Rect.ordered P.h (P.w.sub Y),s',p.extract (r*c) p.size)
  else none

def stripHeight (p : Array Nat) (k : Instruction) : Side :=
  (GridFixed.yCoord k.rows p k.rows 0).add (Side.exact k.extra)

structure Frame where
  index : Nat
  reserve : Rect
  store : Store
  held : Array Nat

namespace Frame
def start (P : Rect) (xs : List Rect) : Frame := ⟨2000,P,Store.empty.logList xs,#[]⟩

def advance (tab : Array Nat) (f : Frame) (k : Instruction) : Option Frame :=
  if f.index ≤ k.stop then
    let t := (Tray.scan tab (k.stop - f.index) f.index ⟨f.store,f.held,none⟩).close
    match gridStep f.reserve t.store t.held k.rows k.cols (stripHeight t.held k) with
    | none => none
    | some (b,v,p) => some ⟨k.stop,b,v,p⟩
  else none

def run (tab : Array Nat) : List Instruction → Frame → Option Frame
  | [], f => some f
  | k :: ks, f =>
    match f.advance tab k with
    | none => none
    | some g => run tab ks g

def accepts (f : Frame) : Bool :=
  decide (f.index = 2^33 ∧ f.held.size = 0) && reservoirTest f.reserve && f.store.done.passes

end Frame

def replay (P : Rect) (xs : List Rect) (tab : Array Nat) (ks : List Instruction) : Bool :=
  match Frame.run tab ks (Frame.start P xs) with
  | some f => f.accepts
  | none => false

end HR.Fixed

import HR.CoreRect

/-! The executable terminal ledger. All arithmetic is unbounded natural
arithmetic. A failed ordinary-row test reserves the whole rectangle for
the end-piece operation. The search is just a hint. -/
namespace HR.Fixed

def ticks : Nat := 2^47
def topIndex : Nat := 495000
def bottomIndex : Nat := 45000
def cut : Nat := ticks * 604 / (10 * bottomIndex)
def binFloor (j : Nat) : Nat := ticks * bottomIndex^3 / j^3
def levels : Array Nat := Array.ofFn fun j : Fin (topIndex+21) => binFloor j.val

@[inline] def level (j : Nat) : Nat := if h : j < topIndex + 21 then
    levels[j]'(by simpa [levels] using h) else binFloor j

theorem level_eq (j : Nat) : level j = binFloor j := by
  unfold level
  split
  · simp [levels]
  · rfl

def seek (height : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f+1, a, b =>
    if b ≤ a+1 then a else
      let m := (a+b)/2
      if height ≤ level m then seek height f m b else seek height f a m

@[inline] def hint (h j : Nat) : Nat :=
  if h ≤ level j then
    if level (j+1) < h then j
    else if level (j+2) < h then j+1
    else seek h 20 bottomIndex topIndex
  else if h ≤ level (j-1) then j-1
  else seek h 20 bottomIndex topIndex

structure Tally where
  widths : Array Nat
  r : Nat
  s : Nat
  last : Nat

@[inline] def pieces (u : Rect) : Nat := (u.h.hi+ticks-1) / ticks

@[inline] def sent (u : Rect) : Nat := max 1 (u.w.lo / u.h.hi)
@[inline] def endWidth (u : Rect) (j : Nat) : Nat :=
  u.w.hi - sent u * level (j+20)

/-- Round up each cost before adding it. The coarser ledger always overestimates. -/
def accountScale : Nat := 2^64
@[inline] def up (n : Nat) := (n+65535) / 65536

namespace Tally

def empty : Tally := ⟨Array.replicate topIndex 0,0,0,bottomIndex⟩

@[inline] def aux (t : Tally) (u : Rect) : Tally :=
  { t with r := t.r + up (pieces u * u.w.hi), s := t.s + up u.h.hi }

@[inline] def width (t : Tally) (j : Nat) : Nat := t.widths[j]?.getD 0

@[inline] def ord (t : Tally) (u : Rect) (j : Nat) : Tally :=
  let e := endWidth u j
  ⟨t.widths.setIfInBounds j (t.width j + up u.w.hi),
    t.r + up (max u.h.hi e), t.s + up (min u.h.hi e), j⟩

/-- Reserve bin 155521 for the end-piece procedure. This changes no
earlier cut. Both side costs of every such box are charged in full. -/
@[inline] def put (t : Tally) (u : Rect) : Tally :=
  if u.h.lo ≤ cut ∨ ticks < u.h.hi then t.aux u else
  let j := hint u.h.hi t.last
  if bottomIndex ≤ j ∧ j < t.widths.size ∧ u.h.hi ≤ level j ∧ level (j+1) < u.h.lo ∧ j ≠ 155521
    then t.ord u j
    else t.aux u

def scoreN (t : Tally) (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => scoreN t l n + (l+n)*t.width (l+n)

def score (t : Tally) (l : Nat) := t.scoreN l 16

def passes (t : Tally) : Bool :=
  decide (100*t.r ≤ accountScale ∧ 1000*t.s ≤ 6*accountScale) &&
    (List.range t.widths.size).all (fun l => decide (100*t.score l ≤ 87*48*accountScale))

end Tally
end HR.Fixed

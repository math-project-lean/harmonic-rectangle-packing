import HR.CoreRect

namespace HR.GridFixed
open HR.Fixed

/-- The integer evaluator uses the same column-major indexing as the real grid. -/
@[inline] def label (r : Nat) (labels : Array Nat) (i j : Nat) : Nat :=
  (labels[i + j * r]?).getD 0

/-- Sum of the first n integer intervals of a sequence. -/
def sumSides (f : Nat → Side) : Nat → Side
  | 0 => Side.exact 0
  | n + 1 => (sumSides f n).add (f n)

def yCoord (r : Nat) (labels : Array Nat) (i j : Nat) : Side :=
  sumSides (fun k => (Rect.tile (label r labels k j)).h) i

namespace Fast

/-- A tail-recursive interval sum. -/
def sumDown (f : Nat → Side) : Nat → Side → Side
  | 0, s => s
  | n + 1, s => sumDown f n ((f n).add s)

/-- Check the dimensions and strip bounds using only array accesses. -/
def fit (r c : Nat) (labels : Array Nat) (X Y : Side) : Bool :=
  decide (0 < r ∧ 0 < c ∧ labels.size = r * c ∧
    (sumDown (fun j => (Rect.tile (label r labels 0 j)).w) c (Side.exact 0)).hi ≤ X.lo ∧
    (sumDown (fun i => (Rect.tile (label r labels i 0)).h) r (Side.exact 0)).hi ≤ Y.lo)

@[inline] def read (a : Array Side) (i : Nat) : Side :=
  (a[i]?).getD (Side.exact 0)

@[inline] def emitRow {α : Type} (step : α → Rect → α) (s : α) (r i j : Nat)
    (currentX previousX previousY currentY height Y : Side) : α :=
  if j = 0 then
    step s (Rect.ordered currentX (if i + 1 = r then Y.sub currentY else height))
  else if i = 0 then s
  else step s (Rect.ordered (currentX.sub previousX) (previousY.sub currentY))

@[inline] def emitTop {α : Type} (step : α → Rect → α) (s : α) (r i : Nat)
    (width height Y : Side) : α :=
  if i + 1 = r then step s (Rect.ordered width (Y.sub height)) else s

/-- Descend through the columns so each neighbor to the left still contains its old height. -/
@[specialize] def columns {α : Type} (step : α → Rect → α) (r : Nat)
    (labels : Array Nat) (Y : Side) (i : Nat) :
    Nat → Side → α → Array Side → Array Side → α × Array Side × Array Side
  | 0, _, s, xs, ys => (s, xs, ys)
  | j + 1, nextX, s, xs, ys =>
    let b := Rect.tile (label r labels i j)
    let oldY := read ys j
    let currentX := nextX.sub b.w
    let newY := oldY.add b.h
    let s := emitRow step s r i j currentX (read xs j) (read ys (j - 1)) oldY b.h Y
    let s := emitTop step s r i b.w newY Y
    columns step r labels Y i j currentX s (xs.setIfInBounds j currentX) (ys.setIfInBounds j newY)

/-- Pass each row's coordinate arrays to the next row. -/
@[specialize] def rows {α : Type} (step : α → Rect → α) (r c : Nat)
    (labels : Array Nat) (X Y : Side) :
    Nat → Nat → α → Array Side → Array Side → α
  | 0, _, s, _, _ => s
  | n + 1, i, s, xs, ys =>
    let (s, xs, ys) := columns step r labels Y i c X s xs ys
    rows step r c labels X Y n (i + 1) s xs ys

/-- Stream all holes through step using two mutable-by-ownership column arrays. -/
@[inline] def run {α : Type} (step : α → Rect → α) (s : α)
    (r c : Nat) (labels : Array Nat) (X Y : Side) : α :=
  rows step r c labels X Y r 0 s (Array.replicate c X) (Array.replicate c (Side.exact 0))

end Fast
end HR.GridFixed

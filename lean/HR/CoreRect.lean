import Std

/-! Integer interval data shared by the executable and its correctness proof. -/
namespace HR.Fixed

def Q : Nat := 2 ^ 80

structure Side where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- The shorter side is stored first, as in the integer checker. -/
structure Rect where
  h : Side
  w : Side
  deriving DecidableEq, Repr

/-- Exact division of a fixed numerator using a high quotient and a remainder. -/
@[inline] def units (n : Nat) : Nat :=
  (2^54 / n)*2^26 + ((2^54 % n)*2^26)/n

namespace Side

def ok (u : Side) : Bool := decide (0 < u.lo) && decide (u.lo ≤ u.hi)

def exact (n : Nat) : Side := ⟨n, n⟩

def enclosed (n : Nat) : Side := ⟨n, n + 1⟩

@[inline] def recip (n : Nat) : Side := let a := units n; ⟨a, a+1⟩

@[inline] def add (a b : Side) : Side := ⟨a.lo + b.lo, a.hi + b.hi⟩

@[inline] def sub (a b : Side) : Side := ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def min (a b : Side) : Side := ⟨Min.min a.lo b.lo, Min.min a.hi b.hi⟩

@[inline] def max (a b : Side) : Side := ⟨Max.max a.lo b.lo, Max.max a.hi b.hi⟩

end Side

namespace Rect

def ok (u : Rect) : Bool := u.h.ok && u.w.ok

@[inline] def ordered (a b : Side) : Rect := ⟨a.min b, a.max b⟩

@[inline] def tile (n : Nat) : Rect := ⟨Side.recip (n + 1), Side.recip n⟩

end Rect
end HR.Fixed

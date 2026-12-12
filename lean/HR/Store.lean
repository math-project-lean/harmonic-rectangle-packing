import HR.Tally

/-! A pure priority queue for untiled rectangles. Correctness of the replay
requires only the multiset identities, not the priority policy. -/
namespace HR.Fixed

@[inline] def smaller (a b : Rect) : Bool :=
  if a.h.lo != b.h.lo then decide (a.h.lo < b.h.lo)
  else if a.h.hi != b.h.hi then decide (a.h.hi < b.h.hi)
  else if a.w.lo != b.w.lo then decide (a.w.lo < b.w.lo)
  else decide (a.w.hi < b.w.hi)

inductive Heap where
  | empty
  | node : Rect → Heap → Heap → Heap

namespace Heap

def merge : Heap → Heap → Heap
  | .empty, t => t
  | t, .empty => t
  | .node x a b, .node y c d =>
    if smaller x y then
      .node y (merge (.node x a b) d) c
    else
      .node x (merge b (.node y c d)) a
termination_by s t => sizeOf s + sizeOf t

def insert (q : Heap) (u : Rect) := merge (.node u .empty .empty) q

def settle : Heap → Tally → Tally
  | .empty, t => t
  | .node u a b, t => settle b (settle a (t.put (Rect.ordered u.w u.h)))

end Heap

structure Store where
  pending : Heap
  tally : Tally

namespace Store
def empty : Store := ⟨.empty,.empty⟩

@[inline] def log (s : Store) (u : Rect) : Store :=
  let z := Rect.ordered u.w u.h
  if ticks < z.h.lo
    then ⟨s.pending.insert z,s.tally⟩
    else ⟨s.pending,s.tally.put z⟩

def logList (s : Store) (xs : List Rect) := xs.foldl log s
def done (s : Store) : Tally := s.pending.settle s.tally
end Store

def reservoirTest (u : Rect) : Bool :=
  decide (u.h.hi ≤ u.w.lo ∧
    4*Q^2 ≤ 25*u.h.lo^2*2^33 ∧
    u.w.hi^2*2^33 ≤ 4*Q^2 ∧
    20*u.h.hi*u.w.hi*2^33 ≤ 11*Q^2)

end HR.Fixed

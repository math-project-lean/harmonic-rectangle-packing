import HR.Store

/-! Pure prefix scanner. The slack function is a heuristic. The legality
test includes the true integer bounds whether or not the hint was good. -/
namespace HR.Fixed

structure Instruction where
  stop : Nat
  rows : Nat
  cols : Nat
  extra : Nat
  deriving Repr

@[inline] def slack (tab : Array Nat) (n : Nat) : Nat :=
  let e := Nat.log2 n
  let len := 2^(e-6)
  let rem := n % len
  let j := (e-10)*64 + ((n/len)-64)
  let v := (tab[j]?.getD 0 * (len-rem) + tab[j+1]?.getD 0 * rem) / len
  let w := units n
  (w / 2^36)*v + ((w % 2^36)*v)/2^36

structure Tray where
  store : Store
  held : Array Nat
  row : Option (Rect × Nat)

namespace Tray

def start (xs : List Rect) : Tray := ⟨Store.empty.logList xs,#[],none⟩

def close (t : Tray) : Tray :=
  match t.row with
  | none => t
  | some (u,_) => ⟨t.store.log u, t.held, none⟩

@[inline] def deferTile (s : Store) (p : Array Nat) (n : Nat) : Tray := ⟨s,p.push n,none⟩

@[inline] def place (s : Store) (p : Array Nat) (u v : Rect) (e : Nat) : Tray :=
  let gap : Rect := ⟨u.h.sub v.h,v.w⟩
  let rem : Rect := ⟨u.h,u.w.sub v.w⟩
  ⟨s.log gap,p,some (rem,e)⟩

def fresh (tab : Array Nat) (s : Store) (p : Array Nat) (n : Nat) (v : Rect) : Tray :=
  match s.pending with
  | .empty => deferTile s p n
  | .node u a b =>
    let e := slack tab n
    let d := e*4/5
    if v.h.hi + e ≤ u.h.lo ∧ v.w.hi + d ≤ u.w.lo then
      place ⟨a.merge b,s.tally⟩ p u v d
    else deferTile s p n

@[inline] def next (tab : Array Nat) (t : Tray) (n : Nat) : Tray :=
  let v := Rect.tile n
  match t.row with
  | none => fresh tab t.store t.held n v
  | some (u,d) =>
    if v.w.hi + d ≤ u.w.lo ∧ v.h.hi ≤ u.h.lo then
      place t.store t.held u v d
    else fresh tab (t.store.log u) t.held n v

def scan (tab : Array Nat) : Nat → Nat → Tray → Tray
  | 0, _, t => t
  | m+1, n, t => scan tab m (n+1) (t.next tab n)

end Tray
end HR.Fixed

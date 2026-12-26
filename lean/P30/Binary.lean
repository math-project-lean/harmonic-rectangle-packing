import P30.Matrix
import P30.Literal

/-! Input notation for natural number literals and balanced lookup trees.
All the input is in ordinary Lean string literals. -/
namespace P30

/-- Four consecutive blocks of switch words share a single storage word. -/
def unstripe (n z : ℕ) : ℕ :=
  let m := (n+3)/4
  let a := fields m z 0 32
  let b := fields m z 32 32
  let c := fields m z 64 32
  let d := fields m z 96 32
  a + up (b + up (c + up d m) m) m

namespace Literal
open Lean Elab Term

private def bank (α : Expr) (v : Array (Nat × Expr)) : Nat → Nat → Nat → Expr
  | 0,i,_ => mkApp2 (Lean.mkConst ``Bank.leaf) α v[i]!.2
  | k+1,i,n =>
    if n ≤ 1 then mkApp2 (Lean.mkConst ``Bank.leaf) α v[i]!.2
    else
      let m := n/2
      mkApp4 (Lean.mkConst ``Bank.fork) α (mkRawNatLit v[i+m]!.1)
        (bank α v k i m) (bank α v k (i+m) (n-m))

private def sizeAt (bs : ByteArray) (i : Nat) : TermElabM Nat := do
  if i+8 > bs.size then throwError "unexpected end of input"
  let mut v := 0
  for j in [i:i+8] do
    let d := bs[j]!.toNat
    if d < 48 || d > 57 then throwError "invalid length"
    v := 10*v + (d-48)
  return v

elab "arrays% " tok:str : term => do
  let bs := tok.getString.toUTF8
  let count ← sizeAt bs 0
  if count == 0 || 8*count > bs.size then throwError "invalid table count"
  let mut v := #[]
  let mut off := 8
  for j in [:count] do
    let n ← sizeAt bs off
    let x ← chunk bs (off+8) (packedSize (8*n))
    v := v.push (j,x)
    off := off+8+packedSize (8*n)
  if off != bs.size then throwError "extra bytes"
  return bank (Lean.mkConst ``Nat) v (v.size.log2+1) 0 v.size

elab "parts% " tok:str cols:num : term => do
  let bs := tok.getString.toUTF8
  let count ← sizeAt bs 0
  if count == 0 || 16*count > bs.size then throwError "invalid chunk count"
  let mut v := #[]
  let mut off := 8
  let mut next := 0
  for _ in [:count] do
    let j ← sizeAt bs off
    let n ← sizeAt bs (off+8)
    if j < next then throwError "unordered data"
    if j != next then v := v.push (next,Lean.mkConst ``Slab.empty)
    let x ← chunk bs (off+16) (packedSize (16*n))
    off := off+16+packedSize (16*n)
    let mut y := mkRawNatLit 0
    if cols.getNat == 2 then
      y ← chunk bs off (packedSize (16*n))
      off := off+packedSize (16*n)
    v := v.push (j,mkApp3 (Lean.mkConst ``Slab.mk) (mkRawNatLit n) x y)
    next := j+1
  if off != bs.size then throwError "extra bytes"
  v := v.push (next,Lean.mkConst ``Slab.empty)
  return bank (Lean.mkConst ``Slab) v (v.size.log2+1) 0 v.size

end Literal
end P30

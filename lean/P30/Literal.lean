import Lean.Elab.Term
import Init.Data.ByteArray.Extra

/-! A string literal represents a natural number. Four blocks of ASCII
characters encode three equally long byte strings. The first three carry
the low six bits, the last carries the remaining two bits of each byte.
All characters have bias 48. This is just input notation for numerals.
The elaborator has no file access and does not decide propositions. -/
namespace P30.Literal
open Lean Elab Term
def decode (s : ByteArray) (d a m : Nat) : Nat :=
  match d with
  | 0 => (s.extract (a*8) (a*8+8)).toUInt64LE!.toNat
  | k+1 =>
    if m == 1 then (s.extract (a*8) (a*8+8)).toUInt64LE!.toNat else
    let b := m/2
    (decode s k a b) ||| ((decode s k (a+b) (m-b)) <<< (64*b))


def packedSize (bytes : Nat) : Nat := (bytes+23)/24*32

def restore (bs : ByteArray) (i len : Nat) : Nat :=
  let words := len / 8
  let bits := len * 2
  let mask := ((1 <<< bits) - 1) / 255
  let payload := decode bs (words.log2+1) (i/8) words
  let z := payload - (((1 <<< (4*bits))-1)/255)*48
  let t := z >>> (3*bits)
  let lo := z &&& ((1 <<< (3*bits))-1)
  let hi := 3*mask
  lo ||| ((t &&& hi) <<< 6) ||| (((t >>> 2) &&& hi) <<< (bits+6)) |||
    (((t >>> 4) &&& hi) <<< (2*bits+6))

def chunk (bs : ByteArray) (i len : Nat) : TermElabM Expr := do
  if len == 0 then return mkRawNatLit 0
  if i+len > bs.size || len % 32 != 0 || i % 8 != 0 then
    throwError "misaligned or incomplete number"
  return mkRawNatLit (restore bs i len)

elab "literal% " tok:str : term => do
  let bs := tok.getString.toUTF8
  chunk bs 0 bs.size

end P30.Literal

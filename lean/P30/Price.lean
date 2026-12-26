import P30.Table

/-! Integer checks on a single price quotation. Both ends of the charge
are read back from the same records that will go into the window sum. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Paid (m w lo hi extra t z : ℕ) : Prop where
  q : Quote m w lo hi (slot t) (slot z) extra (whole t*scale)
    ((tip t-whole t)*scale) (tip z*scale) (slope t)
  high : whole t ≤ tip t
  agree : whole t = whole z
  linear : slope t = slope z
  positive : mark t = 0
  positiveEnd : mark z = 0

theorem Paid.price {m w lo hi extra t z : ℕ} (h : Paid m w lo hi extra t z) :
    fee (cutPay (slot t) (slot z) (whole t) (tip t-whole t) (tip z) (slope t)) =
    signFee t 0 - signFee z 0 := by
  rw [split_fee,Nat.add_sub_of_le h.high,signFee,signFee,h.positive,h.positiveEnd,ite_eq_left rfl,ite_eq_left rfl,bareFee,bareFee,←h.agree,←h.linear]

def Vec.cubed {n : ℕ} (p : Vec n 19) : Vec n 57 := (p.mul p).mul p
def Vec.nextCube {n : ℕ} (p : Vec n 19) :=
  p.cubed.add ((((p.mul p).add p).factor 3).add (Vec.num n 1))

theorem Vec.cubed_read {n} (p : Vec n 19) (i) : p.cubed.read i = (p.read i)^3 := by
  change p.read i*p.read i*p.read i = _
  ring
theorem Vec.nextCube_read {n} (p : Vec n 19) (i) :
    p.nextCube.read i = (p.read i+1)^3 := by
  change p.read i*p.read i*p.read i + ((p.read i*p.read i+p.read i)*3+1) = _
  ring

set_option maxHeartbeats 1600000 in
def paidTest {n : ℕ} (m : Vec n 20) (w : Vec n 59) (lo hi : Vec n 48)
    (extra : Vec n 67) (t z : ℕ) : Guard n :=
  let p := Vec.col n t 0 19
  let q := Vec.col n z 0 19
  let u := Vec.col n t 19 28
  let k := Vec.col n t 47 41
  let d := Vec.col n z 47 41
  let c := Vec.col n t 88 39
  let a := Vec.num n mass
  let b := Vec.num n (mass+1)
  ((Vec.num n J).le p ⊓ᵍ p.le q ⊓ᵍ (Vec.num n (cut+1)).le lo ⊓ᵍ lo.le hi ⊓ᵍ
   hi.le (Vec.num n ticks) ⊓ᵍ (hi.mul p.cubed).le a ⊓ᵍ b.le (hi.mul p.nextCube) ⊓ᵍ
   (lo.mul q.cubed).le a ⊓ᵍ b.le (lo.mul q.nextCube) ⊓ᵍ
   ((m.mul w).factor 60).le (extra.mul p) ⊓ᵍ
   (c.mul hi).le ((k.sub u).factor scale) ⊓ᵍ (d.factor scale).le (c.mul lo) ⊓ᵍ
   u.le k ⊓ᵍ u.eq (Vec.col n z 19 28) ⊓ᵍ c.eq (Vec.col n z 88 39) ⊓ᵍ
   (Vec.col n t 127 1).eq (Vec.zero n) ⊓ᵍ (Vec.col n z 127 1).eq (Vec.zero n)).imply
  (fun i => Paid (m.read i) (w.read i) (lo.read i) (hi.read i) (extra.read i)
    (cell t i) (cell z i)) (by
      intro i _ h
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := h
      change hi.read i*p.cubed.read i ≤ mass at h6
      change mass+1 ≤ hi.read i*p.nextCube.read i at h7
      change lo.read i*q.cubed.read i ≤ mass at h8
      change mass+1 ≤ lo.read i*q.nextCube.read i at h9
      rw [Vec.cubed_read] at h6 h8
      rw [Vec.nextCube_read] at h7 h9
      exact ⟨⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,h11,h12⟩,h13,h14,h15,h16,h17⟩)

def isPaid (n m w lo hi extra t z : ℕ) : Bool :=
  (paidTest (Vec.col n m 0 20) (Vec.col n w 0 59) (Vec.col n lo 0 48)
    (Vec.col n hi 0 48) (Vec.col n extra 0 67) t z).test

theorem paid_ok {n m w lo hi extra t z : ℕ} (ok : isPaid n m w lo hi extra t z = true) :
    ∀ i < n, Paid (readAt (cell m i) 0 20) (readAt (cell w i) 0 59)
      (readAt (cell lo i) 0 48) (readAt (cell hi i) 0 48) (readAt (cell extra i) 0 67)
      (cell t i) (cell z i) :=
  (paidTest (Vec.col n m 0 20) (Vec.col n w 0 59) (Vec.col n lo 0 48)
    (Vec.col n hi 0 48) (Vec.col n extra 0 67) t z).sound ok

end P30

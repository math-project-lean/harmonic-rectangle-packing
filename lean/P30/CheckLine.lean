import P30.Price

/-! Verification of every cut in a slab of terminal runs. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset
set_option maxHeartbeats 2400000

variable {n : ℕ}

def lineMoment (a : Vec n 33) (m : Vec n 20) (A : Vec n 75) (L D : Vec n 52) :
    Guard n :=
  let o := Vec.num n 1
  let b := (a.add m).sub o
  let s := a.add b
  let v := (m.mul m).sub o
  let g := m.factor (2*Q)
  let r := (s.mul s).factor 3
  let d := (a.mul b).factor 12
  (o.le a ⊓ᵍ o.le m ⊓ᵍ (A.mul s).le g ⊓ᵍ g.le ((A.add o).mul s) ⊓ᵍ
    (r.mul L).le (A.mul v) ⊓ᵍ ((A.add o).mul v).le (d.mul D)).imply
    (fun i => MomentCheck (a.read i) 1 (m.read i) (a.read i+m.read i-1)
        (A.read i) (L.read i) (D.read i)) (by
      intro i _ h
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
      have hm : 1 ≤ m.read i := h2
      change A.read i*s.read i ≤ m.read i*(2*Q) at h3
      change m.read i*(2*Q) ≤ (A.read i+1)*s.read i at h4
      change s.read i*s.read i*3*L.read i ≤ A.read i*(m.read i*m.read i-1) at h5
      change (A.read i+1)*(m.read i*m.read i-1) ≤ a.read i*b.read i*12*D.read i at h6
      rw [mul_comm (m.read i)] at h3 h4
      rw [mul_comm _ (L.read i), mul_comm _ 3] at h5
      rw [mul_comm _ (D.read i), mul_comm _ 12,← mul_assoc 12] at h6
      refine ⟨h1,h2,by rw [mul_one]; omega,h3,h4,?_,?_⟩
      · simp only [pow_two,one_mul];exact h5
      · simp only [pow_two,one_mul];exact h6)

def lineEdge (h : ℕ) (a : Vec n 33) (m : Vec n 20) (w : Vec n 59)
    (lo hi : Vec n 48) : Guard n :=
  let one := Vec.num n 1
  let v := a.add one
  let e := a.add m
  let q := Vec.num n Q
  (one.le a ⊓ᵍ one.le m ⊓ᵍ q.le (w.mul a) ⊓ᵍ
    (q.add (lo.mul v)).le ((Vec.lo n h).mul v) ⊓ᵍ
    ((Vec.hi n h).mul e).le (q.add (hi.mul e)) ⊓ᵍ (hi.mul e).le q).imply
    (fun i => ∀ z, EdgeCheck (port (cell h i) z) (a.read i) (m.read i)
      (a.read i+m.read i) (w.read i) (lo.read i) (hi.read i)) (by
        intro i _ e1 z
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := e1
        exact ⟨h1,h2,rfl,h3,h4,h5,h6⟩)

def lineChoice (ramp : Bool) (a : Vec n 33) (m : Vec n 20) (w : Vec n 59)
    (t : ℕ) : Guard n :=
  let u := (Vec.col n t 19 28).factor scale
  let c := Vec.col n t 88 39
  let p := fun i => m.read i*w.read i ≤ whole (cell t i)*scale ∨
    (w.read i ≤ whole (cell t i)*scale ∧
      (a.read i+m.read i)^2 ≤ slope (cell t i)*a.read i)
  if ramp then
    let e := a.add m
    (w.le u ⊓ᵍ (e.mul e).le (c.mul a)).imply p
      (fun _ _ h => Or.inr ⟨h.1,by rw [pow_two];exact h.2⟩)
  else
    ((w.mul m).le u).imply p (fun i _ h => Or.inl (by rw [mul_comm];exact h))

structure Line where
  n : ℕ
  h : ℕ
  w : ℕ
  info : ℕ
  adjust : ℕ
  price : ℕ
  height : ℕ
  t : ℕ
  z : ℕ
  outH : ℕ
  outW : ℕ

namespace Line
variable (l : Line)
def a := Vec.col l.n l.info 0 33
def m := Vec.col l.n l.info 33 20
def e := l.a.add l.m
def base := Vec.col l.n l.info 53 75
def low := Vec.col l.n l.adjust 0 52
def high := Vec.col l.n l.adjust 52 52
def width := Vec.col l.n l.price 0 59
def extra := Vec.col l.n l.price 59 67
def minH := Vec.col l.n l.height 0 48
def maxH := Vec.col l.n l.height 48 48
def sumL := l.base.add l.low
def sumH := (l.base.add (Vec.num l.n 1)).add l.high
def payS := l.m.mul l.maxH
def payR := l.payS.add l.extra

def guard (last ramp : Bool) : Guard l.n :=
  lineMoment l.a l.m l.base l.low l.high ⊓ᵍ l.sumH.le (Vec.lo l.n l.w) ⊓ᵍ
  lineEdge l.h l.a l.m l.width l.minH l.maxH ⊓ᵍ
  lineChoice ramp l.a l.m l.width l.t ⊓ᵍ
  paidTest l.m l.width l.minH l.maxH l.extra l.t l.z ⊓ᵍ
  hitPort last (Vec.lo l.n l.h) (Vec.hi l.n l.h)
    ((Vec.lo l.n l.w).sub l.sumH) ((Vec.hi l.n l.w).sub l.sumL) l.outH l.outW

def table (r s : ℕ) : Sheet :=
  ⟨⟨l.n,l.h,l.w⟩,⟨l.n,l.outH,l.outW⟩,.one l.n l.a.word,.one l.n l.e.word,
    .one l.n l.t,.one l.n l.z,r,s⟩

def test (last ramp : Bool) (r s : ℕ) : Bool :=
  Nat.ble l.n (2^18) && (l.guard last ramp).test &&
  Nat.beq (l.payR.total 18) r && Nat.beq (l.payS.total 18) s

theorem item (last ramp : Bool) (ok : (l.guard last ramp).test = true) (i) (hi : i<l.n) :
    Certified (signal (port (cell l.outH i) (cell l.outW i)) -
      signal (port (cell l.h i) (cell l.w i)) +
      (endpoint (l.a.read i) - endpoint (l.e.read i)) +
      (billed (l.payR.read i) (l.payS.read i) + (signFee (cell l.t i) 0 - signFee (cell l.z i) 0))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (l.guard last ramp).sound ok i hi
  have e1 : Paid (l.m.read i) (l.width.read i) (l.minH.read i) (l.maxH.read i)
      (l.extra.read i) (cell l.t i) (cell l.z i) := h5
  have e2 : l.m.read i*l.width.read i ≤ whole (cell l.t i)*scale ∨
      (l.width.read i ≤ whole (cell l.t i)*scale ∧
      (l.a.read i+l.m.read i)^2 ≤ slope (cell l.t i)*l.a.read i) := by
    cases ramp <;> exact h4
  have e3 : port (cell l.outH i) (cell l.outW i) =
      closeEnd last (side (cell l.h i)) ((side (cell l.w i)).sub
        (momentSide (l.base.read i) (l.low.read i) (l.high.read i))) := by
    cases last <;> exact h6
  rw [e3,←e1.price]
  exact run_job (port_possible _ _) (h3 (cell l.w i)) h1 h2 e1.q e2 last

theorem valid {last ramp : Bool} {r s : ℕ} (ok : l.test last ramp r s = true) :
    (l.table r s).Valid := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨hn,hg⟩,rfl⟩,rfl⟩ := ok
  change l.n ≤ 2^18 at hn
  unfold Sheet.Valid Sheet.entry
  simp only [table,pins_def,ends_def,bills_def,Vec.total_eq _ _ hn,←sum_billed,
    ←sum_sub_distrib,←sum_add_distrib]
  exact Certified.sum _ _ (fun i hi => l.item last ramp hg i (mem_range.mp hi))

#print axioms valid
end Line
end P30

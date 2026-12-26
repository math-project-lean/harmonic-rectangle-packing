import P30.Repeat
import P30.PanelEdge
import P30.TestRoll

/-! The two lists of charges of a rectangular family are flattened in
column-major order. Each list has exactly two price records per member. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Toll where
  rate : ℕ
  span : ℕ
  t : ℕ
  z : ℕ

namespace Toll
variable (h : Toll) {n : ℕ}
def w (n) := Vec.col n h.rate 0 59
def extra (n) := Vec.col n h.rate 59 67
def lo (n) := Vec.col n h.span 0 48
def hi (n) := Vec.col n h.span 48 48
def address (n) := Vec.col n h.span 96 27
def unit (n) := (Vec.col n h.t 19 28).factor scale
def slope (n) := Vec.col n h.t 88 39
def check (m : Vec n 20) := paidTest m (h.w n) (h.lo n) (h.hi n) (h.extra n) h.t h.z
def f (m : Vec n 20) (i : ℕ) :=
  ticket (m.read i) ((h.hi n).read i) ((h.extra n).read i) (cell h.t i) (cell h.z i)
def short (m : Vec n 20) := m.mul (h.hi n)
def long (m : Vec n 20) := (h.short m).add (h.extra n)
def plus (n) := Slab.one n h.t
def minus (n) := Slab.one n h.z

theorem total (m : Vec n 20) (hn : n ≤ 2^18) :
    ∑ i ∈ range n, h.f m i =
    billed ((h.long m).total 18) ((h.short m).total 18) +
    (bills (h.plus n)-bills (h.minus n)) := by
  simp only [f,ticket,sum_add_distrib,sum_billed,sum_sub_distrib,plus,minus,
    bills_def,Vec.total_eq _ _ hn]
  rw [←sum_add_distrib]
  rfl

def single (n : ℕ) := (Vec.num n 1).widen 20
end Toll

structure Fields (n : ℕ) where
  a : Vec n 33
  r : Vec n 6
  c : Vec n 16
  x : Vec n 63
  y : Vec n 61
  u : Vec n 59
  v : Vec n 59

namespace Fields
variable {n : ℕ} (p : Fields n)
def atRow (i : ℕ) : Panel := ⟨p.a.read i,p.r.read i,p.c.read i,p.x.read i,p.y.read i⟩
def expand (k : ℕ) : Fields (n*k) :=
  ⟨p.a.repeatCols k,p.r.repeatCols k,p.c.repeatCols k,p.x.repeatCols k,p.y.repeatCols k,
    p.u.repeatCols k,p.v.repeatCols k⟩
theorem expand_at {i} (hi : i<n) (j k) : (p.expand k).atRow (i+j*n) = p.atRow i := by
  simp only [atRow,expand,Vec.repeat_read _ hi]

def b := p.a.add (p.c.mul p.r)
def r2 := p.r.mul p.r
def delta := p.u.sub p.v
def costR := p.delta.mul (p.c.add p.r2)
def costS := p.delta.mul p.r2
def src : Slab := ⟨n,p.y.word,p.x.word⟩
def start := Slab.one n p.a.word
def stop := Slab.one n p.b.word
def core (i) := billed ((p.atRow i).coreR (p.u.read i) (p.v.read i))
  ((p.atRow i).coreS (p.u.read i) (p.v.read i))

theorem b_read (i) : p.b.read i = (p.atRow i).b := by
  change p.a.read i+p.c.read i*p.r.read i = p.a.read i+p.r.read i*p.c.read i
  rw [mul_comm]

theorem total (hn : n ≤ 2^18) :
    ∑ i ∈ range n, p.core i = billed (p.costR.total 18) (p.costS.total 18) := by
  have he (i) : p.core i = billed (p.costR.read i) (p.costS.read i) := by
    unfold core
    rw [Panel.coreR,Panel.coreS,mul_comm _ (p.u.read i - p.v.read i),
      mul_comm _ (p.u.read i-p.v.read i)]
    rfl
  simp only [he,sum_billed,Vec.total_eq _ _ hn]

theorem exactSide {a : ℕ} (ha : a<2^80) : side a = Side.exact a := by
  simp only [side,readAt,pow_zero,Nat.div_one,Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha,Side.exact,Nat.zero_mod,add_zero]

theorem rooms : pins p.src = ∑ i ∈ range n, signal (p.atRow i).room := by
  rw [src,pins_def]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  change signal (port (cell p.y.word i) (cell p.x.word i)) = _
  rw [port,p.y.rep _ h,p.x.rep _ h,
    exactSide ((p.y.bound _ h).trans (by decide : 2^61<2^80)),
    exactSide ((p.x.bound _ h).trans (by decide : 2^63<2^80))]
  rfl

def guard : Guard n :=
  let o := Vec.num n 1
  let q := Vec.num n Q
  (o.le p.a ⊓ᵍ o.le p.r ⊓ᵍ o.le p.c ⊓ᵍ q.le (p.u.mul p.a) ⊓ᵍ
   (p.v.mul p.b).le q ⊓ᵍ (p.u.mul p.r).le p.y ⊓ᵍ p.delta.le (Vec.num n ticks)).imply
    (fun i => (p.atRow i).Fit (p.u.read i) (p.v.read i)) (by
      intro i _ h
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
      change p.v.read i*p.b.read i ≤ Q at h5
      change p.u.read i*p.r.read i ≤ p.y.read i at h6
      rw [p.b_read] at h5
      rw [mul_comm] at h6
      exact ⟨h1,h2,h3,h4,h5,h6,h7⟩)

def multiplicity (k : ℕ) :=
  if k=0 then p.c.widen 20 else Toll.single n

def largeTop (h : Toll) : Guard n :=
  (h.check (p.c.widen 20) ⊓ᵍ (h.w n).eq p.u ⊓ᵍ ((h.lo n).add (p.u.mul p.r)).le p.y ⊓ᵍ
    p.y.le ((h.hi n).add (p.v.mul p.r)) ⊓ᵍ (h.hi n).le p.v ⊓ᵍ p.u.le (h.unit n) ⊓ᵍ
    (p.b.mul p.b).le (((h.slope n).mul p.a).mul p.r2)).imply
    (fun i => (p.atRow i).TopCheck (p.u.read i) (p.v.read i) ((h.lo n).read i)
      ((h.hi n).read i) ((h.extra n).read i) (cell h.t i) (cell h.z i)) (by
      intro i _ h0
      obtain ⟨h1,e,h2,h3,h4,h5,h6⟩ := h0
      change Paid _ ((h.w n).read i) _ _ _ _ _ at h1
      change (h.w n).read i = p.u.read i at e
      rw [e] at h1
      change (h.lo n).read i + p.u.read i*p.r.read i ≤ p.y.read i at h2
      change p.y.read i ≤ (h.hi n).read i+p.v.read i*p.r.read i at h3
      change p.b.read i*p.b.read i ≤ _ at h6
      rw [mul_comm] at h2 h3
      rw [p.b_read] at h6
      exact ⟨h1,h2,h3,h4,h5,by rw [pow_two,pow_two];exact h6⟩)
end Fields
end P30

import P30.PanelGuards

noncomputable section
namespace P30
open HR HR.Fixed Finset
set_option maxHeartbeats 1800000

structure Subtotal where
  r : ℕ
  s : ℕ
  plus : Slab
  minus : Slab

def Subtotal.due (x : Subtotal) := billed x.r x.s + (bills x.plus - bills x.minus)
def Toll.subtotal {n} (h : Toll) (m : Vec n 20) : Subtotal :=
  ⟨(h.long m).total 18,(h.short m).total 18,h.plus n,h.minus n⟩

namespace Fields
variable {n : ℕ} (p : Fields n)

def table (l t : Subtotal) (r s : ℕ) : Sheet where
  src := p.src
  beginAt := p.start
  endAt := p.stop
  plus := l.plus.join t.plus
  minus := l.minus.join t.minus
  costR := r
  costS := s

def sumR (l t : Subtotal) := p.costR.total 18+(l.r+t.r)
def sumS (l t : Subtotal) := p.costS.total 18+(l.s+t.s)

theorem group (l t : Subtotal) (left top : ℕ → Entry)
    (hn : n≤2^18) (f : p.guard.test = true)
    (hl : ∑ i ∈ range n, left i = l.due) (ht : ∑ i ∈ range n, top i = t.due)
    (ok : ∀ i<n, (p.atRow i).Fit (p.u.read i) (p.v.read i) →
       (p.atRow i).foot 0 ≤ (p.atRow i).w ∧
       Cover (batch (p.atRow i).r (p.atRow i).leftHole) (left i) ∧
       Cover (batch (p.atRow i).c (p.atRow i).topHole) (top i)) :
    (p.table l t (p.sumR l t) (p.sumS l t)).Valid := by
  have raw (i) (hi : i ∈ range n) :
      Certified (-signal (p.atRow i).room +
        (endpoint (p.a.read i) - endpoint (p.b.read i)) +
        (p.core i + (left i + top i))) := by
    have h : (p.atRow i).Fit (p.u.read i) (p.v.read i) := p.guard.sound f _ (mem_range.mp hi)
    obtain ⟨hx,h1,h2⟩ := ok i (mem_range.mp hi) h
    rw [p.b_read]
    exact h.panel hx h1 h2
  have r := Certified.sum _ _ raw
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,p.total hn,hl,ht,
    Subtotal.due] at r
  have add (a b c d) : billed (a+b) (c+d) = billed a c + billed b d :=
    congrArg fee (rent_add a c b d)
  unfold Sheet.Valid Sheet.entry
  simp only [table,p.rooms,start,stop,ends_def,sumR,sumS,add]
  have hxy (x y) : bills (x.join y) = bills x + bills y := Slab.eval_join _ _ _
  rw [hxy,hxy,show pins Slab.empty = 0 from Slab.eval_empty _,zero_sub]
  apply r.congr
  intro t
  simp only [Pi.add_apply,Pi.sub_apply]
  abel
end Fields

structure Panels where
  n : ℕ
  r : ℕ
  k : ℕ
  a : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  side : Toll
  al : ℕ
  dz : ℕ
  top : Toll

namespace Panels
variable (g : Panels)
def p : Fields g.n :=
  ⟨Vec.col g.n g.a 0 33,Vec.col g.n (repeatN g.n g.r) 0 6,Vec.col g.n g.c 0 16,
   Vec.col g.n g.x 0 63,Vec.col g.n g.y 0 61,Vec.col g.n g.u 0 59,Vec.col g.n g.v 0 59⟩

def sideDue (i) := ∑ j ∈ range g.r, g.side.f (Toll.single (g.n*g.r)) (i+j*g.n)
def topDue (i) :=
  if g.k=0 then g.top.f (g.p.c.widen 20) i else
    ∑ j ∈ range g.k, g.top.f (Toll.single (g.n*g.k)) (i+j*g.n)
def l := g.side.subtotal (Toll.single (g.n*g.r))
def t :=
  if g.k=0 then g.top.subtotal (g.p.c.widen 20) else g.top.subtotal (Toll.single (g.n*g.k))
def topOK : Bool :=
  if g.k=0 then (g.p.largeTop g.top).test else
    (g.p.c.eq (Vec.col g.n (repeatN g.n g.k) 0 16)).test &&
    ((g.p.expand g.k).shortTop (Vec.coords g.n g.k 10) g.top).test
def table := g.p.table g.l g.t
def test (r s : ℕ) : Bool :=
  Nat.ble g.n (2^18) && Nat.ble (g.n*g.r) (2^18) && Nat.ble (g.n*g.k) (2^18) &&
  Nat.blt g.r (2^6) && Nat.ble g.k (2^10) && g.p.guard.test &&
  ((g.p.expand g.r).sideTest (Vec.coords g.n g.r 6) g.side g.al g.dz).test &&
  g.topOK && Nat.beq (g.p.sumR g.l g.t) r && Nat.beq (g.p.sumS g.l g.t) s

theorem valid {r s} (ok : g.test r s = true) : (g.table r s).Valid := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,hl⟩,ht⟩,hr⟩,hk⟩,hf⟩,hs⟩,hw⟩,rfl⟩,rfl⟩ := ok
  change g.n≤2^18 at hn
  change g.r<2^6 at hr
  change g.k≤2^10 at hk
  apply g.p.group g.l g.t g.sideDue g.topDue hn hf
  · unfold sideDue
    rw [columns_sum]
    exact g.side.total _ hl
  · unfold topDue t
    by_cases h : g.k=0
    · simp only [h,ite_true]
      exact g.top.total _ hn
    · simp only [h,ite_false]
      rw [columns_sum]
      exact g.top.total _ ht
  intro i hi hp
  have e : (g.p.atRow i).r = g.r := by
    change readAt (cell (repeatN g.n g.r) i) 0 6 = _
    rw [rep_repeat _ (hr.trans (by decide : 2^6<R)) _ hi,readAt,pow_zero,Nat.div_one,
      Nat.mod_eq_of_lt hr]
  obtain ⟨a,b⟩ := g.p.left_ok hr.le hs hi e hp
  refine ⟨a,b,?_⟩
  unfold topDue
  unfold topOK at hw
  split
  next h =>
    rw [ite_eq_left h] at hw
    exact g.p.wide_ok hw hi hp
  next h =>
    rw [ite_eq_right h,Bool.and_eq_true] at hw
    have e := (g.p.c.eq (Vec.col g.n (repeatN g.n g.k) 0 16)).sound hw.1 _ hi
    change (g.p.atRow i).c = readAt (cell (repeatN g.n g.k) i) 0 16 at e
    rw [rep_repeat _ (hk.trans_lt (by decide : 2^10<R)) _ hi,readAt,pow_zero,Nat.div_one,
      Nat.mod_eq_of_lt (hk.trans_lt (by decide : 2^10<2^16))] at e
    exact g.p.short_ok hk hw.2 hi e hp

#print axioms valid
end Panels
end P30

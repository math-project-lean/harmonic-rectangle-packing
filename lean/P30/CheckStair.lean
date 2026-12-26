import P30.Bars
import P30.EarlyList
import P30.CheckCut

/-! Dimension and label checks on all cells of an early grid. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset
set_option maxHeartbeats 1800000

structure Mosaic where
  r : ℕ
  c : ℕ
  X : ℕ
  H : ℕ
  label : ℕ
  w : ℕ
  h : ℕ
  x : ℕ
  y : ℕ
  dh : ℕ
  dw : ℕ

namespace Mosaic
variable (g : Mosaic)

def n := g.r*g.c
def a := Vec.col g.n g.label 0 23
def e := g.a.add (Vec.num g.n 1)

def s : Stair :=
  ⟨g.r,g.c,side g.X,side g.H,g.a.read,
    fun i => Side.enclosed (readAt (cell g.w i) 0 70),
    fun i => Side.enclosed (readAt (cell g.h i) 0 70),
    fun i => side (cell g.x i),fun i => side (cell g.y i),fun i => port (cell g.dh i) (cell g.dw i)⟩

def Xs := Bars.load g.n g.x
def Ys := Bars.load g.n g.y
def next := Bars.load g.n (down (cat g.n g.x (repeatN g.r g.X)) g.r)
def frontMask : Vec g.n 1 := (starts g.r g.c).init 1
def Y0 := Bars.choose g.frontMask (Bars.zero g.n) (g.Ys.step 1)
def widths := Bars.unit g.n g.w
def heights := Bars.unit g.n g.h

def body : Guard g.n :=
  let q := Vec.num g.n Q
  let one := Vec.num g.n 1
  ((g.a.step 1).add one).le g.a ⊓ᵍ
  (g.widths.lo.mul g.a).le q ⊓ᵍ q.le (g.widths.hi.mul g.a) ⊓ᵍ
  (g.heights.lo.mul g.e).le q ⊓ᵍ q.le (g.heights.hi.mul g.e) ⊓ᵍ
  (g.Xs.lo.add g.widths.hi).eq g.next.lo ⊓ᵍ (g.Xs.hi.add g.widths.lo).eq g.next.hi ⊓ᵍ
  g.Ys.lo.eq (g.Y0.lo.add g.heights.lo) ⊓ᵍ g.Ys.hi.eq (g.Y0.hi.add g.heights.hi)

def basic : Bool :=
  Nat.blt 0 g.r && Nat.blt 0 g.c && Nat.blt g.X R && Nat.blt g.H R &&
    Nat.ble (side (cell g.y (g.r-1))).hi (side g.H).hi &&
    g.body.test

theorem next_read {i} (hi : i < g.n) (hx : g.X<R) :
    g.next.read i = g.s.nextX i := by
  rw [next,Bars.load_read,cell_down,Stair.nextX]
  change side (cell _ (i+g.r)) =
    if i+g.r<g.n then side (cell g.x (i+g.r)) else side g.X
  split
  next h => rw [cat_low _ h]
  next h =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [hj,cat_high,rep_repeat _ hx j (by omega)]

theorem Y0_read {i} (hi : i < g.n) (hr : 0<g.r) :
    g.Y0.read i = g.s.beforeY i := by
  have hm := Nat.mod_lt i hr
  have hd : i/g.r<g.c := (Nat.div_lt_iff_lt_mul hr).mpr
    (by rw [mul_comm];exact hi)
  have hs := starts_read hm hd.le
  rw [Nat.mod_add_div'] at hs
  rw [Y0,Bars.choose_read,Stair.beforeY]
  change (if (starts g.r g.c).read i=0 then (g.Ys.step 1).read i else (Bars.zero g.n).read i)
    = if i%g.r=0 then Side.exact 0 else side (cell g.y (i-1))
  rw [hs]
  split
  next h => simp [Bars.zero_read]
  next h =>
    have hz : 1 ≤ i := by
      by_contra! e
      have : i=0 := by omega
      simp [this] at h
    simp [Bars.step_read _ hz,Ys,Bars.load_read]

theorem within {i} (hi : i<g.n) (ht : g.body.test = true) :
    (0<g.a.read i ∧ (0 < i → g.a.read (i-1)<g.a.read i)) ∧
    (g.s.w i).Holds (HR.tile (g.s.a i)).w ∧
    (g.s.h i).Holds (HR.tile (g.s.a i)).h := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := g.body.sound ht _ hi
  change (if i<1 then 0 else g.a.read (i-1)) + 1 ≤ g.a.read i at h0
  have ha : 0<g.a.read i := by omega
  have inc : 0 < i → g.a.read (i-1)<g.a.read i := by
    intro hd
    rw [ite_eq_right (by omega : ¬i<1)] at h0
    exact h0
  refine ⟨⟨ha,inc⟩,enclosure ha h1 h2,?_⟩
  change (Side.enclosed (readAt (cell g.h i) 0 70)).Holds (1/((g.a.read i:ℝ)+1))
  simpa only [Nat.cast_add,Nat.cast_one] using
    (enclosure (a:=g.a.read i+1) (z:=readAt (cell g.h i) 0 70) (by omega) h3 h4)

theorem steps {i} (hi : i<g.n) (hr : 0<g.r) (hx : g.X<R) (ht : g.body.test = true) :
    ((g.s.x i).lo + (g.s.w i).hi = (g.s.nextX i).lo ∧
     (g.s.x i).hi + (g.s.w i).lo = (g.s.nextX i).hi) ∧
    g.s.y i = (g.s.beforeY i).add (g.s.h i) := by
  obtain ⟨_,_,_,_,_,h5,h6,h7,h8⟩ := g.body.sound ht _ hi
  rw [←g.next_read hi hx,←g.Y0_read hi hr]
  exact ⟨⟨h5,h6⟩,congrArg₂ Side.mk h7 h8⟩
end Mosaic
end P30

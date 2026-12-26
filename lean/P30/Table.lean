import P30.Slab
import P30.Rows

/-! A table records the six collections that are to be matched, together
with the two scalar totals. No choice of an ordering of the cuts is used. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def readAt (x p b : ℕ) := x / 2^p % 2^b
def side (x : ℕ) : Side :=
  ⟨readAt x 0 80,readAt x 0 80 + readAt x 80 48⟩

def port (h w : ℕ) : Rect := ⟨side h,side w⟩
theorem port_possible (h w) : possible (port h w) :=
  possible_of_le (Nat.le_add_right ..) (Nat.le_add_right ..)

def signPort (h w : ℕ) := signal (port h w)
def signEnd (a _ : ℕ) := endpoint a

def beam (p u k c l : ℕ) : ℝ :=
  if p < l then ((u*scale:ℕ):ℝ) + c*(heightAt l-heightAt (l+16))
  else if p < l+16 then ((k*scale:ℕ):ℝ) - c*heightAt (l+16) else 0

def beamFee (p u k c : ℕ) : Entry := fee (rates 0 0 (beam p u k c))

def slot (x : ℕ) := readAt x 0 19
def whole (x : ℕ) := readAt x 19 28
def tip (x : ℕ) := readAt x 47 41
def slope (x : ℕ) := readAt x 88 39
def mark (x : ℕ) := readAt x 127 1
def bareFee (x : ℕ) := beamFee (slot x) (whole x) (tip x) (slope x)
def signFee (x _ : ℕ) := if mark x = 0 then bareFee x else -bareFee x

theorem split_fee (p q u k d c : ℕ) :
    fee (cutPay p q u k d c) = beamFee p u (u+k) c - beamFee q u d c := by
  funext t
  simp only [Pi.sub_apply,beamFee,fee,cutPay,rates]
  generalize t.coord = i
  match i with
  | 0 | 1 => simp [bill]
  | _+2 =>
    simp only [bill,norm,strip,front,back,beam,Nat.add_mul,Nat.cast_add]
    ring

def pins := Slab.eval signPort
def ends := Slab.eval signEnd
def bills := Slab.eval signFee
def billed (r s : ℕ) := fee (rent r s)

structure Sheet where
  src : Slab := .empty
  dst : Slab := .empty
  beginAt : Slab := .empty
  endAt : Slab := .empty
  plus : Slab := .empty
  minus : Slab := .empty
  costR : ℕ := 0
  costS : ℕ := 0

namespace Sheet

def join (x y : Sheet) : Sheet :=
  ⟨x.src.join y.src,x.dst.join y.dst,x.beginAt.join y.beginAt,x.endAt.join y.endAt,
    x.plus.join y.plus,x.minus.join y.minus,x.costR+y.costR,x.costS+y.costS⟩

def entry (x : Sheet) : Entry :=
  pins x.dst - pins x.src + (ends x.beginAt - ends x.endAt) +
    (billed x.costR x.costS + (bills x.plus - bills x.minus))

def Valid (x : Sheet) := Certified x.entry

theorem entry_join (x y : Sheet) : entry (join x y) = entry x + entry y := by
  simp only [entry,join,pins,ends,bills,billed,Slab.eval_join,rent_add,fee_add]
  abel

theorem Valid.join {x y : Sheet} (hx : Valid x) (hy : Valid y) : Valid (x.join y) := by
  unfold Valid;rw [entry_join];exact Certified.add hx hy

theorem valid_empty : Valid {} := by
  simp only [Valid,entry,pins,ends,billed,bills,Slab.eval_empty,rent_zero,fee_zero,sub_self,
    add_zero,Certified.zero]

end Sheet

theorem sum_billed {ι : Type*} (s : Finset ι) (r t : ι → ℕ) :
    ∑ i ∈ s, billed (r i) (t i) = billed (∑ i ∈ s, r i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [billed]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi,ih]
    exact (congrArg fee (rent_add ..)).symm

theorem pins_def (n h w : ℕ) :
    pins ⟨n,h,w⟩ = ∑ i ∈ range n, signal (port (cell h i) (cell w i)) := rfl
theorem bills_def (n u : ℕ) :
    bills (.one n u) = ∑ i ∈ range n, signFee (cell u i) 0 := rfl

variable {n b c d : ℕ}
theorem ends_def (a : Vec n b) :
    ends (.one n a.word) = ∑ i ∈ range n, endpoint (a.read i) :=
  sum_congr rfl (fun _ hi => congrArg endpoint (a.rep _ (mem_range.mp hi)))

def Guard.imply (g : Guard n) (p : ℕ → Prop)
    (h : ∀ i, i<n → g.pred i → p i) : Guard n :=
  ⟨g.test,p,fun e i hi => h i hi (g.sound e i hi)⟩

infixr:32 " ⊓ᵍ " => Guard.both

namespace Vec
def col (n x p b : ℕ) (h : p+b ≤ bits := by decide) : Vec n b :=
  ⟨fields n x p b,fun i => readAt (cell x i) p b,(Rep.id n x).shift h,
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def lo (n x : ℕ) : Vec n 80 := col n x 0 80
def hi (n x : ℕ) : Vec n 81 := (lo n x).add (col n x 80 48)
def min (x : Vec n b) (y : Vec n c) (h : b≤127 := by decide) (k : c≤127 := by decide) :=
  x.sub (x.sub y h k) h h
def max (x : Vec n b) (y : Vec n c) (h : b≤127 := by decide) (k : c≤127 := by decide) :=
  y.add (x.sub y h k) (by omega)

theorem min_read (x : Vec n b) (y : Vec n c) (h : b≤127) (k : c≤127) (i : ℕ) :
    (x.min y h k).read i = Min.min (x.read i) (y.read i) := by
  change x.read i - (x.read i-y.read i) = _
  omega
theorem max_read (x : Vec n b) (y : Vec n c) (h : b≤127) (k : c≤127) (i : ℕ) :
    (x.max y h k).read i = Max.max (x.read i) (y.read i) := by
  change y.read i + (x.read i-y.read i) = _
  omega

end Vec

def hitPort {e : ℕ} (t : Bool) (a : Vec n b) (A : Vec n c) (z : Vec n d) (Z : Vec n e)
    (h w : ℕ) (ha : b ≤ 127 := by decide) (hA : c ≤ 127 := by decide)
    (hz : d ≤ 127 := by decide) (hZ : e ≤ 127 := by decide) : Guard n :=
  let p := fun i => port (cell h i) (cell w i) =
    closeEnd t ⟨a.read i,A.read i⟩ ⟨z.read i,Z.read i⟩
  if ht : t then
    ((Vec.lo n h).eq (z.min a hz ha) ⊓ᵍ (Vec.hi n h).eq (Z.min A hZ hA) ⊓ᵍ
     (Vec.lo n w).eq (z.max a hz ha) ⊓ᵍ (Vec.hi n w).eq (Z.max A hZ hA)).imply p (by
      intro i _ e1
      obtain ⟨e2,e3,e4,e5⟩ := e1
      dsimp only [Vec.eq] at e2 e3 e4 e5
      rw [Vec.min_read] at e2 e3
      rw [Vec.max_read] at e4 e5
      change (side (cell h i)).lo = _ at e2
      change (side (cell h i)).hi = _ at e3
      change (side (cell w i)).lo = _ at e4
      change (side (cell w i)).hi = _ at e5
      simp only [p,port,closeEnd,ht,ite_true,Rect.ordered,Side.min,Side.max]
      exact congrArg₂ Rect.mk (congrArg₂ Side.mk e2 e3) (congrArg₂ Side.mk e4 e5))
  else
    ((Vec.lo n h).eq a ⊓ᵍ (Vec.hi n h).eq A ⊓ᵍ
     (Vec.lo n w).eq z ⊓ᵍ (Vec.hi n w).eq Z).imply p (by
      intro i _ e1
      obtain ⟨e2,e3,e4,e5⟩ := e1
      change (side (cell h i)).lo = _ at e2
      change (side (cell h i)).hi = _ at e3
      change (side (cell w i)).lo = _ at e4
      change (side (cell w i)).hi = _ at e5
      simp only [p,port,closeEnd,ht]
      exact congrArg₂ Rect.mk (congrArg₂ Side.mk e2 e3) (congrArg₂ Side.mk e4 e5))

end P30

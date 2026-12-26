import P30.CheckStair

/-! For a grid with n cells the output word has n+1 positions. Position
zero and the rest of column zero give the left border. Position (j+1)r
gives top gap j. All other positions give the interior gaps. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

theorem pins_one {h w : ℕ} (hh : h<R) (hw : w<R) : pins ⟨1,h,w⟩ = signal (port h w) := by
  rw [pins_def,sum_range_one,cell,cell,pow_zero,Nat.div_one,Nat.div_one,
    Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hw]

namespace Mosaic
variable (g : Mosaic) {i j k : ℕ}

def inCol : Vec (g.n+1) 1 := inLeft g.r g.c
def last : Vec (g.n+1) 1 := lastLeft g.r g.c
def first : Vec (g.n+1) 1 := starts g.r g.c
def hor := Bars.load (g.n+1) g.x
def pre := (Bars.load (g.n+1) g.y).step 1
def gap := (Bars.const (g.n+1) g.H).sub g.pre

def W := Bars.choose g.inCol g.hor (Bars.choose g.first
  ((Bars.unit (g.n+1) g.w).step 1) (g.hor.sub (g.hor.step 1)))
def Y := Bars.choose g.inCol (Bars.choose g.last g.gap (Bars.unit (g.n+1) g.h))
  (Bars.choose g.first g.gap ((g.pre.step g.r).sub g.pre))

def edge := (hitPort true g.Y.lo g.Y.hi g.W.lo g.W.hi g.dh g.dw).test &&
  Nat.blt (side g.H).hi (2^80)

theorem out (ok : g.edge = true) (hk : k<g.n+1) :
    g.s.out k = Rect.ordered (g.W.read k) (g.Y.read k) := by
  simp only [edge,Bool.and_eq_true] at ok
  exact (hitPort true g.Y.lo g.Y.hi g.W.lo g.W.hi g.dh g.dw).sound ok.1 k hk

theorem pre_read (hk : 1≤k) : g.pre.read k = g.s.y (k-1) := by
  rw [pre,Bars.step_read _ hk];rfl
theorem left_read (hi : i<g.r) : g.inCol.read i = 1 := by
  rw [inCol,inLeft_read,ite_eq_left hi]
theorem far_read (hi : g.r ≤ i) : g.inCol.read i = 0 := by
  rw [inCol,inLeft_read,ite_eq_right (not_lt.mpr hi)]

theorem side_out (ok : g.edge=true) (hc : 0<g.c) (hh : g.H<R) (hi : i<g.r) :
    g.s.out i = Rect.ordered (g.s.x i)
    (if i+1=g.r then g.s.H.sub (g.s.beforeY i) else g.s.h i) := by
  have h : i<g.n+1 := by
    have hm := labelIndex hi hc
    rw [zero_mul,add_zero] at hm
    exact hm.trans (Nat.lt_succ_self _)
  have hr := Nat.zero_lt_of_lt hi
  rw [g.out ok h,W,Y,Bars.choose_read,Bars.choose_read _ (Bars.choose _ _ _) _ _,
    g.left_read hi,ite_eq_right (by decide : ¬1=0),ite_eq_right (by decide : ¬1=0),
    Bars.choose_read,last,lastLeft_read hr]
  by_cases he : i+1=g.r
  · rw [ite_eq_left he,ite_eq_right (by decide : ¬1=0),ite_eq_left he,
      gap,Bars.sub_read,Bars.const_read hh h]
    have e : g.pre.read i = g.s.beforeY i := by
      rw [Stair.beforeY]
      change _ = if i%g.r=0 then _ else _
      rw [Nat.mod_eq_of_lt hi]
      split
      next a => subst i;rfl
      next a => exact g.pre_read (by omega)
    rw [e];rfl
  · simp only [he,ite_false,ite_true];rfl

theorem top_out (ok : g.edge=true) (hr : 0<g.r) (hh : g.H<R) (hj : j<g.c) :
    g.s.out ((j+1)*g.r) = Rect.ordered (g.s.w ((j+1)*g.r-1))
      (g.s.H.sub (g.s.y ((j+1)*g.r-1))) := by
  have h : (j+1)*g.r<g.n+1 := by
    unfold n
    rw [mul_comm g.r]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hj)
  have h1 : g.r≤(j+1)*g.r := by rw [Nat.succ_mul];omega
  have h2 : 1≤(j+1)*g.r := by omega
  have hs : g.first.read ((j+1)*g.r) = 1 := by
    simpa only [first,zero_add,ite_true] using starts_read hr (show j+1≤g.c from hj)
  rw [g.out ok h,W,Y,Bars.choose_read,Bars.choose_read g.inCol _ _ _,
    g.far_read h1,ite_eq_left rfl,ite_eq_left rfl,
    Bars.choose_read,Bars.choose_read g.first g.gap _ _,hs,
    ite_eq_right (by decide : ¬1=0),ite_eq_right (by decide : ¬1=0),
    Bars.step_read _ h2,gap,Bars.sub_read,Bars.const_read hh h,g.pre_read h2]
  rfl

theorem middle_out (ok : g.edge=true) (hi : i<g.r-1) (hj : j<g.c-1) :
    let k := i+1+(j+1)*g.r
    g.s.out k = Rect.ordered ((g.s.x k).sub (g.s.x (k-1)))
      ((g.s.y (k-g.r-1)).sub (g.s.y (k-1))) := by
  intro k
  have hi' : i+1<g.r := by omega
  have hj' : j+1<g.c := by omega
  have h : k<g.n+1 := Nat.lt_succ_of_lt (labelIndex hi' hj')
  have hr : g.r<k := by unfold k; rw [Nat.succ_mul];omega
  have hs : g.first.read k = 0 := by
    exact (starts_read hi' hj'.le).trans (ite_eq_right (by omega : i+1≠0))
  rw [g.out ok h,W,Y,Bars.choose_read,Bars.choose_read g.inCol _ _ _,
    g.far_read hr.le,ite_eq_left rfl,ite_eq_left rfl,
    Bars.choose_read,Bars.choose_read g.first g.gap _ _,hs,ite_eq_left rfl,ite_eq_left rfl,
    Bars.sub_read,Bars.sub_read,Bars.step_read g.hor (by omega : 1≤k),
    Bars.step_read g.pre hr.le,g.pre_read (by omega : 1≤k-g.r),g.pre_read (by omega : 1≤k)]
  rfl

theorem correct (ok : g.basic=true) (he : g.edge=true) : g.s.Check := by
  simp only [basic,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨hr,hc⟩,hx⟩,hh⟩,height⟩,ht⟩ := ok
  refine ⟨hr,hc,Nat.le_add_right ..,Nat.le_add_right ..,height,
    fun i hi => (g.within hi ht).1.1, fun i hi => (g.within hi ht).1.2,
    fun i hi => (g.within hi ht).2.1, fun i hi => (g.within hi ht).2.2,
    fun i hi => (g.steps hi hr hx ht).1, fun i hi => (g.steps hi hr hx ht).2,
    fun i hi => g.side_out he hc hh hi,fun i j hi hj => g.middle_out he hi hj,
    fun j hj => g.top_out he hr hh hj⟩

def table : Sheet where
  src := ⟨1,(side g.H).hi,g.X⟩
  dst := ⟨g.n+1,g.dh,g.dw⟩
  beginAt := .one g.n g.a.word
  endAt := .one g.n g.e.word

theorem valid (ok : g.basic=true) (he : g.edge=true) : g.table.Valid := by
  have a := g.s.certify (g.correct ok he)
  simp only [edge,Bool.and_eq_true,Nat.blt_eq] at he
  have hh : (side g.H).hi < 2^80 := he.2
  have hx : g.X<R := by
    simp only [basic,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
    exact ok.1.1.1.2
  have h : port (side g.H).hi g.X = g.s.room := by
    change Rect.mk (side (side g.H).hi) _ = Rect.mk (Side.exact (side g.H).hi) _
    congr 1
    generalize (side g.H).hi = q at hh ⊢
    simp only [side,readAt,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hh,
      Nat.div_eq_of_lt hh,Nat.zero_mod,add_zero,Side.exact]
  unfold Sheet.Valid Sheet.entry
  simp only [table,pins_def,ends_def,billed,rent_zero,fee_zero,
    show bills Slab.empty=0 from Slab.eval_empty _,sub_self,add_zero]
  have u := pins_one (hh.trans (by decide : 2^80<R)) hx
  rw [pins_def,h] at u
  rw [u]
  exact a
#print axioms valid
end Mosaic
end P30

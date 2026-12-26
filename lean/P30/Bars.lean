import P30.Repeat

/-! Packed interval operations and masks for the row and column
boundaries of a column-major grid. -/
namespace P30
open HR HR.Fixed

variable {n b k i j r c x : ℕ}
def Vec.choose (m : Vec n 1) (x y : Vec n b) (hb : b<bits := by decide) : Vec n b :=
  let a := x.keep m hb
  let d := y.keep m.flip hb
  let f := fun i => if m.read i=0 then y.read i else x.read i
  have h : Rep n (a.word+d.word) f := by
    have e (i) : a.read i + d.read i = f i := by
      change (if m.read i=0 then 0 else x.read i) +
        (if (if m.read i=0 then 1 else 0)=0 then 0 else y.read i) = _
      dsimp only [f]
      split <;> simp
    apply (a.rep.add d.rep _).ext (fun i _ => e i)
    intro i hi
    rw [e]
    unfold f
    split
    · exact y.under (by unfold bits at hb;omega) i hi
    · exact x.under (by unfold bits at hb;omega) i hi
  ⟨_,f,h,fun i hi => by
    unfold f
    split
    · exact y.bound _ hi
    · exact x.bound _ hi⟩

structure Bars (n : ℕ) where
  lo : Vec n 81
  hi : Vec n 81

namespace Bars
variable (p : Bars n)
def read (i : ℕ) : Side := ⟨p.lo.read i,p.hi.read i⟩
def load (n x : ℕ) : Bars n := ⟨(Vec.lo n x).widen 81,Vec.hi n x⟩
def zero (n : ℕ) : Bars n := ⟨(Vec.zero n).widen 81,(Vec.zero n).widen 81⟩
def const (n x : ℕ) := load n (repeatN n x)
def unit (n x : ℕ) : Bars n :=
  let z := Vec.col n x 0 70
  ⟨z.widen 81,(z.add (Vec.num n 1)).widen 81⟩
def sub (q : Bars n) : Bars n := ⟨p.lo.sub q.hi,p.hi.sub q.lo⟩
def step (k : ℕ) : Bars n := ⟨p.lo.step k,p.hi.step k⟩
def choose (m : Vec n 1) (a d : Bars n) : Bars n :=
  ⟨m.choose a.lo d.lo,m.choose a.hi d.hi⟩

theorem load_read (n x i) : (load n x).read i = side (cell x i) := rfl
theorem const_read (hx : x<R) (hi : i<n) : (const n x).read i = side x := by
  rw [const,load_read,rep_repeat n hx _ hi]
theorem unit_read (n x i) : (unit n x).read i = Side.enclosed (readAt (cell x i) 0 70) := rfl
theorem zero_read (n i) : (zero n).read i = Side.exact 0 := rfl
theorem sub_read (q : Bars n) (i) : (p.sub q).read i = (p.read i).sub (q.read i) := rfl
theorem step_read (h : k ≤ i) : (p.step k).read i = p.read (i-k) := by
  change Side.mk (if i<k then 0 else _) (if i<k then 0 else _) = _
  rw [ite_eq_right (not_lt.mpr h),ite_eq_right (not_lt.mpr h)]
  rfl
theorem choose_read (m : Vec n 1) (a d : Bars n) (i) :
    (choose m a d).read i = if m.read i=0 then d.read i else a.read i := by
  change Side.mk (if _ then _ else _) (if _ then _ else _) = _
  split <;> rfl
end Bars

def starts (r c : ℕ) := Vec.col (r*c+1) (copies r 1 (c.log2+1)) 0 1
def inLeft (r c : ℕ) := Vec.col (r*c+1) (trim r (ones r)) 0 1
def lastLeft (r c : ℕ) := Vec.col (r*c+1) (up 1 (r-1)) 0 1

theorem one_cell (i : ℕ) : cell 1 i = if i=0 then 1 else 0 := by
  split
  next h => subst i;decide
  next h =>
    apply cell_zero_above (n:=1) (by omega)
    rw [up_eq,one_mul,pow_one];decide

theorem starts_read (hi : i<r) (hj : j≤c) :
    (starts r c).read (i+j*r) = if i=0 then 1 else 0 := by
  change readAt (cell _ _) 0 1 = _
  rw [cell_copies (Rep.id _ 1) hi (hj.trans_lt Nat.lt_log2_self),one_cell]
  split <;> decide

theorem inLeft_read (r c i : ℕ) : (inLeft r c).read i = if i<r then 1 else 0 := by
  change readAt (cell _ _) 0 1 = _
  split
  next h => rw [trim_rep _ _ _ h,rep_ones _ _ h];exact (by decide : readAt 1 0 1 = 1)
  next h => rw [cell_zero_above (le_of_not_gt h) (trim_lt _ _)];decide

theorem lastLeft_read (hr : 0<r) (c i : ℕ) :
    (lastLeft r c).read i = if i+1=r then 1 else 0 := by
  change readAt (cell _ _) 0 1 = _
  by_cases h : i<r-1
  · rw [cell_up_zero _ h,ite_eq_right (by omega : ¬i+1=r)];decide
  · rw [cell_up _ (le_of_not_gt h),one_cell]
    split
    next e => rw [ite_eq_left (by omega : i+1=r)];decide
    next e => rw [ite_eq_right (by omega : ¬i+1=r)];decide

end P30

import HR.Fixed
import HR.Seed
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
Accounting for a finite family of independent rectangular cuts.

Each output port describes a whole interval of possible actual dimensions.
An outgoing rectangle can be used only once, and only by a cut which works
for **every** point of that interval. The order of the cuts is not supplied.
-/ 
noncomputable section
namespace P30
open HR HR.Fixed

abbrev Ports := Multiset Rect
abbrev Boxes := Multiset HR.Box
abbrev Labels := Multiset ℕ
abbrev Tax := ℕ → ℝ

def bill (r s : ℝ) (f : Tax) : Tax
  | 0 => r
  | 1 => s
  | i+2 => f (i+J)

def charge (A E : Boxes) := bill
  (longSum E + (A.map startR).sum) (shortSum E + (A.map startS).sum)
  (fun j => load j A)

@[simp] theorem charge_zero : charge 0 0 = 0 := by
  ext i
  match i with
  | 0 | 1 | _+2 => simp [charge,bill,longSum,shortSum]

@[simp] theorem charge_add (A E A' E' : Boxes) :
    charge (A+A') (E+E') = charge A E + charge A' E' := by
  ext i
  match i with
  | 0 | 1 | _+2 => simp [charge,bill,longSum,shortSum] <;> ring

def Admissible (A E : Boxes) : Prop :=
  (∀ a ∈ A, initialOrd a) ∧ ∀ e ∈ E, Row e

variable {B B' C A A' E E' : Boxes} {U V U' V' : Ports} {N N' : Labels} {c c' : Tax}

theorem Admissible.add (h : Admissible A E) (h' : Admissible A' E') :
    Admissible (A+A') (E+E') := by
  constructor
  · intro a ha; exact (Multiset.mem_add.mp ha).elim (h.1 a) (h'.1 a)
  · intro a ha; exact (Multiset.mem_add.mp ha).elim (h.2 a) (h'.2 a)

theorem Admissible.nonneg (h : Admissible A E) :
    0 ≤ area A ∧ 0 ≤ area E := by
  have good {b : HR.Box} (hb : Row b) : b.good := ⟨hb.1.le.trans hb.2.1, hb.1.le⟩
  exact ⟨area_nonneg (fun x hx => good (h.1 x hx).1),area_nonneg (fun x hx => good (h.2 x hx))⟩

/-- The port at its lower endpoints. -/
def lowBox (r : Rect) : HR.Box := ⟨(r.w.lo:ℝ) / Q, (r.h.lo:ℝ) / Q⟩
def possible (r : Rect) : Prop := r.Holds (lowBox r)
def least (U : Ports) : ℝ := area (U.map lowBox)

theorem possible_of_le {r : Rect} (w : r.w.lo ≤ r.w.hi) (h : r.h.lo ≤ r.h.hi) :
    possible r := by
  simp [possible,lowBox,Rect.Holds,Side.Holds,mul_div_cancel₀ _ Q_real_pos.ne',w,h]

theorem possible_of_holds {r : Rect} {p : HR.Box} (h : r.Holds p) : possible r :=
  possible_of_le (Nat.cast_le.mp (h.1.1.trans h.1.2)) (Nat.cast_le.mp (h.2.1.trans h.2.2))

@[simp] theorem least_zero : least 0 = 0 := by simp [least]
@[simp] theorem least_one (r : Rect) : least {r} = (lowBox r).area := by simp [least]
@[simp] theorem least_add (U V : Ports) : least (U+V) = least U + least V := by simp [least]
@[simp] theorem least_cons (r : Rect) (U : Ports) :
    least (r ::ₘ U) = (lowBox r).area + least U := by simp [least]

theorem least_le (h : Multiset.Rel Rect.Holds U B) : least U ≤ area B := by
  induction h with
  | zero => simp
  | @cons a b U B h _ ih =>
    rw [least_cons,area_cons]
    refine add_le_add ?_ ih
    unfold HR.Box.area lowBox
    exact mul_le_mul ((div_le_iff₀' Q_real_pos).mpr h.1.1) ((div_le_iff₀' Q_real_pos).mpr h.2.1)
      (div_nonneg (Nat.cast_nonneg _) Q_real_pos.le) (Side.nonneg_of_holds h.1)

def Out (B : Boxes) (V : Ports) (N : Labels) (c : Tax) : Prop :=
  ∃ C A E : Boxes, Part B (N.map HR.tile + C + A + E) ∧
    Multiset.Rel Rect.Holds V C ∧ Admissible A E ∧ charge A E ≤ c

namespace Out
theorem id (h : Multiset.Rel Rect.Holds U B) : Out B U 0 0 := by
  refine ⟨B,0,0,?_,h,by simp [Admissible],by simp⟩
  simpa using Part.refl B

theorem before (p : Part B' B) (h : Out B V N c) : Out B' V N c := by
  obtain ⟨C,A,E,p',h⟩ := h
  exact ⟨C,A,E,p.trans p',h⟩

theorem mono (h : Out B V N c) (le : c ≤ c') : Out B V N c' := by
  obtain ⟨C,A,E,p,r,s,q⟩ := h
  exact ⟨C,A,E,p,r,s,q.trans le⟩

theorem parallel (h : Out B V N c) (h' : Out B' V' N' c') :
    Out (B+B') (V+V') (N+N') (c+c') := by
  obtain ⟨X,A,E,p,r,s,b⟩ := h
  obtain ⟨X',A',E',p',r',s',b'⟩ := h'
  refine ⟨X+X',A+A',E+E',?_,r.add r',s.add s',?_⟩
  · apply (p.parallel p').trans
    apply Part.congr
    rw [Multiset.map_add]
    ac_rfl
  · rw [charge_add]; exact fun i => add_le_add (b i) (b' i)

theorem feed (h : Out B U N c)
    (h' : ∀ B', Multiset.Rel Rect.Holds U B' → Out B' V N' c') :
    Out B V (N+N') (c+c') := by
  obtain ⟨X,A,E,p,r,s,b⟩ := h
  obtain ⟨X',A',E',p',r',s',b'⟩ := h' X r
  refine ⟨X',A+A',E+E',?_,r',s.add s',?_⟩
  · apply (p.trans (((p'.extraLeft _).extra A).extra E)).trans
    apply Part.congr
    rw [Multiset.map_add]
    ac_rfl
  · rw [charge_add]; exact fun i => add_le_add (b i) (b' i)

theorem area_bound (h : Out B V N c) :
    area (N.map HR.tile) + least V ≤ area B := by
  obtain ⟨X,A,E,p,r,s,_⟩ := h
  have he := p.eq
  rw [area_add,area_add,area_add] at he
  linarith only [he,least_le r,s.nonneg.1,s.nonneg.2]
end Out

/-- A physical operation with one input rectangle. -/
structure Job where
  src : Rect
  dst : Ports
  tiles : Labels
  cost : Tax

def Job.Valid (j : Job) : Prop :=
  possible j.src ∧ (∀ n ∈ j.tiles, 0 < n) ∧ 0 ≤ j.cost ∧
  ∀ b, j.src.Holds b → Out {b} j.dst j.tiles j.cost

def needs (D : Multiset Job) := D.map Job.src
def returns (D : Multiset Job) := (D.map Job.dst).sum
def labels (D : Multiset Job) := (D.map Job.tiles).sum
def price (D : Multiset Job) := (D.map Job.cost).sum

theorem total_area {D : Multiset Job} (h : ∀ j ∈ D, j.Valid) :
    area ((labels D).map HR.tile) + least (returns D) ≤ least (needs D) := by
  induction D using Multiset.induction_on with
  | empty => simp [labels,returns,needs]
  | cons j D ih =>
    have v := h j (by simp)
    have p := (v.2.2.2 _ v.1).area_bound
    rw [area_one] at p
    have t := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    simp only [labels,returns,needs,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_add,area_add,least_cons,least_add] at *
    linarith only [p,t]

end P30


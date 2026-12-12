import HR.Cuts
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Exact refinements in any rectangular packing context. -/
noncomputable section
namespace HR

structure Part (A B : Multiset Box) : Prop where
  move : Move A B
  eq : area B = area A

namespace Part

variable {A B C D : Multiset Box} {b : Box}

theorem refl (A : Multiset Box) : Part A A := ⟨Move.refl _,rfl⟩
theorem congr (e : A = B) : Part A B := by subst B; exact refl _
theorem trans (a : Part A B) (c : Part B C) : Part A C :=
  ⟨a.move.trans c.move,c.eq.trans a.eq⟩
theorem parallel (a : Part A B) (c : Part C D) : Part (A+C) (B+D) :=
  ⟨a.move.parallel c.move,by rw [area_add,area_add,a.eq,c.eq]⟩
theorem extra (a : Part A B) (C : Multiset Box) : Part (A+C) (B+C) :=
  a.parallel (refl _)
theorem extraLeft (a : Part A B) (C : Multiset Box) : Part (C+A) (C+B) :=
  (refl _).parallel a
theorem compose_add {E F : Multiset Box} (h : Part A (B+C)) (h' : Part C (D+E))
    (he : B+D=F) : Part A (F+E) := by
  rw [← he,add_assoc]
  exact h.trans (h'.extraLeft B)
theorem splitW (b : Box) {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ b.w) :
    Part {b} ({⟨x,b.h⟩} + {⟨b.w-x,b.h⟩}) := by
  exact ⟨Move.splitW _ hx hb,by simp [Box.area]; ring⟩
theorem splitH (b : Box) {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ b.h) :
    Part {b} ({⟨b.w,y⟩} + {⟨b.w,b.h-y⟩}) := by
  exact ⟨Move.splitH _ hy hb,by simp [Box.area]; ring⟩
theorem horizontal {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : x+y = b.w) (hv : h=b.h) :
    Part {b} ({⟨x,h⟩} + {⟨y,h⟩}) :=
  ⟨Move.horizontal hx hy heq hv, by simp [Box.area, ← heq, ←hv]; ring⟩
theorem vertical {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : x+y = b.h) (hv : w=b.w) :
    Part {b} ({⟨w,x⟩} + {⟨w,y⟩}) :=
  ⟨Move.vertical hx hy heq hv,by simp [Box.area,←heq,←hv]; ring⟩
theorem swap (b : Box) : Part {b} {b.swap} :=
  ⟨Move.swap _,by simp⟩
theorem sort (b : Box) : Part {b} {b.sorted} :=
  ⟨Move.sort _,by simp⟩
theorem unsort (b : Box) : Part {b.sorted} {b} :=
  ⟨Move.unsort _,by simp⟩
theorem split_equal {n : ℕ} (hne : 0<n) {d : ℝ} (hd : 0 ≤ d) (hb : (n:ℝ)*d = b.w) :
    Part {b} (Multiset.replicate n ⟨d,b.h⟩) := by
  refine ⟨Move.split_equal hne hd hb, ?_⟩
  simp [area,Box.area,nsmul_eq_mul,←hb,mul_assoc]

theorem each {ι : Type*} (S : Multiset ι) (f : ι → Box) (g : ι → Multiset Box)
    (rule : ∀ i ∈ S, Part {f i} (g i)) :
    Part (S.map f) ((S.map g).sum) := by
  induction S using Multiset.induction_on with
  | empty => simpa using refl 0
  | cons a S ih =>
    rw [Multiset.map_cons, ←Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons]
    exact (rule _ (by simp)).parallel (ih (fun i hi => rule _ (Multiset.mem_cons_of_mem hi)))

theorem eachMap {ι : Type*} (S : Multiset ι) (f g : ι → Box)
    (rule : ∀ i ∈ S, Part {f i} {g i}) : Part (S.map f) (S.map g) := by
  induction S using Multiset.induction_on with
  | empty => simpa using refl 0
  | cons a S ih =>
    rw [Multiset.map_cons, ←Multiset.singleton_add, Multiset.map_cons, ← Multiset.singleton_add]
    exact (rule _ (by simp)).parallel (ih (fun i hi => rule _ (Multiset.mem_cons_of_mem hi)))

theorem allSorted (S : Multiset Box) : Part S (S.map Box.sorted) := by
  simpa using eachMap S id Box.sorted (fun i _ => sort i)

theorem throwAway (h : area A = 0) : Part A 0 := ⟨Move.drop A,by rw [area_zero,h]⟩
theorem ignoreW (h : b.w = 0) : Part {b} 0 := throwAway (by simp [Box.area,h])
theorem ignoreH (h : b.h = 0) : Part {b} 0 := throwAway (by simp [Box.area,h])

/-- Place an ordered family of unrotated tiles along one edge of a strip.
The residuals above and to the right of the tiles are both present. -/
theorem shelf (s : Multiset Box) {w h : ℝ}
    (hok : ∀ t ∈ s, t.good ∧ t.h ≤ h)
    (hfit : (s.map Box.w).sum ≤ w) :
    Part {⟨w,h⟩} (s + s.map (fun t => (⟨t.w,h-t.h⟩:Box)) + {⟨w-(s.map Box.w).sum,h⟩}) := by
  induction s using Multiset.induction_on generalizing w with
  | empty =>
    simp
    exact refl _
  | cons t s ih =>
    obtain ⟨⟨hw,ht⟩,hh⟩ := hok t (by simp)
    have sw : 0 ≤ (s.map Box.w).sum := by
      apply Multiset.sum_nonneg
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
      exact (hok u (Multiset.mem_cons_of_mem hu)).1.1
    rw [Multiset.map_cons, Multiset.sum_cons] at hfit
    have a := splitW (⟨w,h⟩:Box) hw (by dsimp; linarith)
    have c := splitH (⟨t.w,h⟩:Box) ht hh
    have d := ih (w:=w-t.w) (fun i hi => hok i (Multiset.mem_cons_of_mem hi)) (by linarith)
    apply (a.trans (c.parallel d)).trans
    apply congr
    simp only [Multiset.map_cons, Multiset.sum_cons, sub_add_eq_sub_sub]
    simp only [← Multiset.singleton_add]
    rw [show (⟨t.w,t.h⟩:Box) = t from rfl]
    ac_rfl

end Part

theorem tile_good (n : ℕ) : (tile n).good := by
  unfold Box.good tile
  dsimp
  constructor <;> positivity

theorem area_nonneg {S : Multiset Box} (h : ∀ t ∈ S, t.good) : 0 ≤ area S := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  exact mul_nonneg (h u hu).1 (h u hu).2

end HR


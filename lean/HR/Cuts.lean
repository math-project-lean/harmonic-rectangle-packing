import HR.Shape
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
noncomputable section
namespace HR

variable {b u : Box} {A B C D : Multiset Box}

theorem Move.refl (A : Multiset Box) : Move A A := fun _ _ h => h
theorem Move.trans (h : Move A B) (k : Move B C) : Move A C :=
  fun _ _ p => k _ _ (h _ _ p)
theorem Move.extra (h : Move A B) (C : Multiset Box) : Move (A+C) (B+C) := by
  intro b L p
  rw [add_assoc] at p ⊢
  exact h _ _ p
theorem Move.extraLeft (h : Move A B) (C : Multiset Box) : Move (C+A) (C+B) := by
  rw [add_comm C A,add_comm C B]
  exact h.extra C
theorem Move.parallel (h : Move A B) (k : Move C D) : Move (A+C) (B+D) :=
  (h.extra C).trans (k.extraLeft B)
theorem Move.apply (h : Move A B) (p : Packed u A) : Packed u B := by
  simpa using h u 0 (by simpa)
theorem Move.single (h : Move {b} B) : Packed b B := h.apply (Packed.refl b)

theorem pairwise_single {α : Type*} {r : α → α → Prop} [Std.Symm r] (a : α) :
    ({a} : Multiset α).Pairwise r :=
  (Multiset.pairwise_coe_iff_pairwise (r := r) (l := [a])).mpr (by simp)

theorem Move.twopieces (p q : Block) (hp : p.inside b) (hq : q.inside b) (hs : p.sep q) :
    Move {b} ({p.box} + {q.box}) := by
  apply Packed.move
  refine ⟨({p} : Multiset Block) + {q}, by rw [Multiset.map_add]; simp, ?_, ?_⟩
  · simp only [Multiset.mem_add, Multiset.mem_singleton]
    rintro a (rfl|rfl)
    · exact hp
    · exact hq
  · rw [pairs_plus]
    exact ⟨pairwise_single _,pairwise_single _,by simpa using hs⟩

theorem Move.swap (b : Box) : Move {b} {b.swap} := by
  apply Packed.move
  refine ⟨{⟨b.swap,0,0,true⟩}, by simp, ?_, pairwise_single _⟩
  simp [Block.inside,Block.width,Block.height,Box.swap]
theorem Move.sort (b : Box) : Move {b} {b.sorted} := by
  rcases b.sorted_eq with h|h
  · rw [h]; exact .refl _
  · rw [h]; exact .swap _
theorem Move.unsort (b : Box) : Move {b.sorted} {b} := by
  rcases b.sorted_eq with h|h
  · rw [h]; exact .refl _
  · rw [h]; exact .swap _

theorem Move.horizontal {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : x+y = b.w) (hv : h=b.h) :
    Move {b} ({⟨x,h⟩} + {⟨y,h⟩}) := by
  subst h
  apply Move.twopieces ⟨⟨x,b.h⟩,0,0,false⟩ ⟨⟨y,b.h⟩,x,0,false⟩
  · simp [Block.inside,Block.width,Block.height, ← heq,hy]
  · simp [Block.inside,Block.width,Block.height,hx,heq]
  · exact .inl (by simp [Block.width])

theorem Move.vertical {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (heq : x+y = b.h) (hv : w=b.w) :
    Move {b} ({⟨w,x⟩} + {⟨w,y⟩}) := by
  subst w
  apply Move.twopieces ⟨⟨b.w,x⟩,0,0,false⟩ ⟨⟨b.w,y⟩,0,x,false⟩
  · simp [Block.inside,Block.width,Block.height, ← heq,hy]
  · simp [Block.inside,Block.width,Block.height,hx,heq]
  · exact .inr (.inr (.inl (by simp [Block.height])))

theorem Move.splitW (b : Box) {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ b.w) :
    Move {b} ({⟨x,b.h⟩} + {⟨b.w-x,b.h⟩}) :=
  .horizontal hx (sub_nonneg.mpr hb) (by abel) rfl

theorem Move.splitH (b : Box) {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ b.h) :
    Move {b} ({⟨b.w,y⟩} + {⟨b.w,b.h-y⟩}) :=
  .vertical hy (sub_nonneg.mpr hb) (by abel) rfl

theorem Move.drop (A : Multiset Box) : Move A 0 := by
  intro b L
  induction A using Multiset.induction_on with
  | empty => exact id
  | cons a A ih =>
    classical
    rw [Multiset.cons_add]
    rintro ⟨l,hl,hin,hpw⟩
    obtain ⟨p,hp,_,he⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hl
    rw [← Multiset.cons_erase hp,←Multiset.singleton_add,pairs_plus] at hpw
    exact ih ⟨l.erase p,he,fun q hq => hin q (Multiset.mem_of_mem_erase hq),hpw.2.1⟩

theorem Move.split_equal {n : ℕ} (hne : 0<n) {d : ℝ} (hd : 0 ≤ d) (hb : (n:ℝ)*d = b.w) :
    Move {b} (Multiset.replicate n ⟨d,b.h⟩) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h : d = b.w := by simpa using hb
      rw [Multiset.replicate_one, h]
      exact .refl _
    | succ n =>
      let y : ℝ := (↑(n+1:ℕ) : ℝ)*d
      have hy : 0≤y := mul_nonneg (Nat.cast_nonneg _) hd
      have hh : d+y=b.w := by unfold y; push_cast at *; linarith
      rw [Multiset.replicate_succ, ← Multiset.singleton_add]
      exact (Move.horizontal hd hy hh rfl).trans
        ((ih (b:= ⟨y,b.h⟩) (Nat.succ_pos _) rfl).extraLeft _)

theorem Move.each {ι : Type*} (S : Multiset ι) (f : ι → Box) (g : ι → Multiset Box)
    (rule : ∀ i ∈ S, Move {f i} (g i)) :
    Move (S.map f) ((S.map g).sum) := by
  induction S using Multiset.induction_on with
  | empty => simpa using Move.refl 0
  | cons a S ih =>
    rw [Multiset.map_cons, ←Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons]
    exact (rule _ (by simp)).parallel (ih (fun i hi => rule _ (Multiset.mem_cons_of_mem hi)))

theorem Move.eachMap {ι : Type*} (S : Multiset ι) (f g : ι → Box)
    (rule : ∀ i ∈ S, Move {f i} {g i}) : Move (S.map f) (S.map g) := by
  induction S using Multiset.induction_on with
  | empty => simpa using Move.refl 0
  | cons a S ih =>
    rw [Multiset.map_cons, ←Multiset.singleton_add, Multiset.map_cons, ← Multiset.singleton_add]
    exact (rule _ (by simp)).parallel (ih (fun i hi => rule _ (Multiset.mem_cons_of_mem hi)))

end HR


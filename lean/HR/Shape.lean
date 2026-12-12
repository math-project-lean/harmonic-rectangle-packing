import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local rectangular decompositions. Occurrences are retained even when sizes repeat.
Coordinates may be transposed at any step. We allow zero sides in this interface
so a cut at an edge needs no exceptional bookkeeping.
-/
noncomputable section
namespace HR

structure Box where
  w : ℝ
  h : ℝ

def sq : Box := ⟨1,1⟩
def tile (n : ℕ) : Box := ⟨1 / (n : ℝ), 1 / ((n:ℝ)+1)⟩
def Box.area (B : Box) : ℝ := B.w * B.h
def Box.swap (B : Box) : Box := ⟨B.h, B.w⟩
def Box.good (B : Box) : Prop := 0 ≤ B.w ∧ 0 ≤ B.h
def Box.sorted (B : Box) : Box := ⟨max B.w B.h, min B.w B.h⟩
def area (s : Multiset Box) : ℝ := (s.map Box.area).sum

@[simp] theorem area_zero : area 0 = 0 := by simp [area]
@[simp] theorem area_one (b : Box) : area {b} = b.area := by simp [area]
@[simp] theorem area_add (s t : Multiset Box) : area (s+t) = area s + area t := by
  simp [area]
@[simp] theorem area_cons (b : Box) (s : Multiset Box) : area (b ::ₘ s) = b.area + area s := by
  simp [area]
@[simp] theorem Box.swap_area (b : Box) : b.swap.area = b.area := by
  simp [Box.area, Box.swap, mul_comm]
theorem Box.sorted_eq (b : Box) : b.sorted = b ∨ b.sorted = b.swap := by
  rcases le_total b.h b.w with h|h
  · left; simp [Box.sorted, max_eq_left h, min_eq_right h]
  · right; simp [Box.sorted, max_eq_right h, min_eq_left h, Box.swap]
@[simp] theorem Box.sorted_area (b : Box) : b.sorted.area = b.area := by
  rcases b.sorted_eq with h|h <;> simp [h]

structure Block where
  box : Box
  x : ℝ
  y : ℝ
  rot : Bool

namespace Block

def width (p : Block) : ℝ := if p.rot then p.box.h else p.box.w
def height (p : Block) : ℝ := if p.rot then p.box.w else p.box.h
def inside (b : Box) (p : Block) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.width ≤ b.w ∧ p.y + p.height ≤ b.h
def sep (p q : Block) : Prop :=
  p.x + p.width ≤ q.x ∨ q.x + q.width ≤ p.x ∨
  p.y + p.height ≤ q.y ∨ q.y + q.height ≤ p.y
theorem sep_symm {p q : Block} (h : p.sep q) : q.sep p := by
  rcases h with h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))
instance : Std.Symm sep := ⟨fun _ _ => sep_symm⟩

def dock (p q : Block) : Block :=
  if p.rot then ⟨q.box, p.x+q.y, p.y+q.x, !q.rot⟩
  else ⟨q.box, p.x+q.x, p.y+q.y, q.rot⟩

@[simp] theorem dock_box (p q : Block) : (p.dock q).box = q.box := by
  simp [dock]; split <;> rfl

theorem dock_bounds {p q : Block} (h : inside p.box q) :
    p.x ≤ (p.dock q).x ∧ p.y ≤ (p.dock q).y ∧
    (p.dock q).x + (p.dock q).width ≤ p.x + p.width ∧
    (p.dock q).y + (p.dock q).height ≤ p.y + p.height := by
  rcases h with ⟨hx,hy,hw,hh⟩
  cases hp : p.rot <;> cases hq : q.rot <;>
    simp only [dock, width, height, hp, hq, Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false] at * <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem dock_inside {b : Box} {p q : Block} (hp : inside b p) (hq : inside p.box q) :
    inside b (p.dock q) := by
  obtain ⟨a,c,d,e⟩ := dock_bounds hq
  exact ⟨hp.1.trans a,hp.2.1.trans c,d.trans hp.2.2.1,e.trans hp.2.2.2⟩

theorem dock_other {p q z : Block} (h : inside p.box q) (hz : p.sep z) :
    (p.dock q).sep z := by
  obtain ⟨a,b,c,d⟩ := dock_bounds h
  rcases hz with t|t|t|t
  · exact .inl (c.trans t)
  · exact .inr (.inl (t.trans a))
  · exact .inr (.inr (.inl (d.trans t)))
  · exact .inr (.inr (.inr (t.trans b)))

theorem dock_sep (p : Block) {q z : Block} (h : q.sep z) : (p.dock q).sep (p.dock z) := by
  cases hp : p.rot <;> cases hq : q.rot <;> cases hz : z.rot <;>
    simp [dock,sep,width,height,hp,hq,hz,add_assoc] at h ⊢ <;> tauto
end Block

theorem pairs_plus {α : Type*} {R : α → α → Prop} [Std.Symm R] (x y : Multiset α) :
    (x+y).Pairwise R ↔ x.Pairwise R ∧ y.Pairwise R ∧ ∀ a ∈ x, ∀ b ∈ y, R a b := by
  induction x using Quot.inductionOn with
  | _ l =>
    induction y using Quot.inductionOn with
    | _ m =>
      change ((l : Multiset α) + (m : Multiset α)).Pairwise R ↔
        (l : Multiset α).Pairwise R ∧ (m : Multiset α).Pairwise R ∧ ∀ a ∈ (l : Multiset α), ∀ b ∈ (m : Multiset α), R a b
      rw [Multiset.coe_add]
      simp only [Multiset.pairwise_coe_iff_pairwise, List.pairwise_append,
        Multiset.mem_coe]

theorem pairs_map {α β : Type*} {R : β → β → Prop} [Std.Symm R] {f : α → β}
    {s : Multiset α} (h : s.Pairwise (fun a b => R (f a) (f b))) :
    (s.map f).Pairwise R := by
  have : Std.Symm (fun a b => R (f a) (f b)) := ⟨fun _ _ => Std.Symm.symm _ _⟩
  induction s using Quot.inductionOn with
  | _ l =>
    change (↑(l.map f) : Multiset β).Pairwise R
    rw [Multiset.pairwise_coe_iff_pairwise, List.pairwise_map]
    exact Multiset.pairwise_coe_iff_pairwise.mp h

theorem pairs_imp {α : Type*} {R S : α → α → Prop} [Std.Symm R] [Std.Symm S]
    {s : Multiset α} (h : s.Pairwise R) (imp : ∀ a ∈ s, ∀ b ∈ s, R a b → S a b) :
    s.Pairwise S := by
  induction s using Quot.inductionOn with
  | _ l =>
    exact Multiset.pairwise_coe_iff_pairwise.mpr
      (List.Pairwise.imp_of_mem (fun ha hb => imp _ ha _ hb)
        (Multiset.pairwise_coe_iff_pairwise.mp h))

def Packed (b : Box) (S : Multiset Box) : Prop :=
  ∃ l : Multiset Block, l.map Block.box = S ∧ (∀ p ∈ l, p.inside b) ∧ l.Pairwise Block.sep

def Move (A B : Multiset Box) : Prop :=
  ∀ (b : Box) (L : Multiset Box), Packed b (A+L) → Packed b (B+L)

theorem Packed.refl (b : Box) : Packed b {b} := by
  refine ⟨{⟨b,0,0,false⟩}, by simp, ?_, ?_⟩
  · simp [Block.inside,Block.width,Block.height]
  · exact (Multiset.pairwise_coe_iff_pairwise (r := Block.sep) (l := [⟨b,0,0,false⟩])).mpr (by simp)

theorem Packed.move {b : Box} {B : Multiset Box} (h : Packed b B) : Move {b} B := by
  classical
  rintro u L ⟨l,hl,hi,hs⟩
  rw [Multiset.singleton_add] at hl
  obtain ⟨p,hp,hpb,he⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hl
  subst b
  have hm := hi _ hp
  rw [← Multiset.cons_erase hp, ← Multiset.singleton_add,pairs_plus] at hs
  obtain ⟨r,hr,hrin,hrp⟩ := h
  refine ⟨r.map p.dock + l.erase p, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, Multiset.map_map, ← hr]
    simp
  · intro z hz
    rcases Multiset.mem_add.mp hz with h'|h'
    · obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp h'
      exact Block.dock_inside hm (hrin q hq)
    · exact hi _ (Multiset.mem_of_mem_erase h')
  · rw [pairs_plus]
    refine ⟨pairs_map ?_, hs.2.1, ?_⟩
    · have : Std.Symm (fun a b => (p.dock a).sep (p.dock b)) := ⟨fun _ _ => Block.sep_symm⟩
      exact pairs_imp hrp (fun _ _ _ _ => Block.dock_sep p)
    · intro a ha d hd
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp ha
      exact Block.dock_other (hrin _ hq) (hs.2.2 p (by simp) d hd)

end HR


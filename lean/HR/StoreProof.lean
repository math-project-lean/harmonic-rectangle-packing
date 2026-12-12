import HR.Store
import HR.Ledger

/-! Physical interpretation of the executable store. A transfer to the
terminal ledger always refines the collection of unused rectangles. -/
noncomputable section
namespace HR.Fixed

namespace Heap

def bag : Heap → Multiset Rect
  | .empty => 0
  | .node u a b => u ::ₘ (a.bag+b.bag)

theorem bag_merge (a b : Heap) : (merge a b).bag = a.bag + b.bag := by
  induction a,b using merge.induct with
  | case1 t => simp [merge,bag]
  | case2 t h => rw [merge] <;> simp [bag] <;> exact h
  | case3 x a b y c d h ih =>
    rw [merge, ite_eq_left h, bag, ih, bag, bag, ← Multiset.singleton_add,
      ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl
  | case4 x a b y c d h ih =>
    rw [merge, ite_eq_right h, bag, ih, bag, bag, ← Multiset.singleton_add,
      ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

theorem bag_insert (a : Heap) (u : Rect) : (a.insert u).bag = u ::ₘ a.bag := by
  simp [insert,bag_merge,bag]

end Heap

theorem sorted_le (r : Box) : r.sorted.h ≤ r.sorted.w :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem forall₂_rel {U : List Rect} {Z : List Box}
    (h : List.Forall₂ Rect.Holds U Z) : Multiset.Rel Rect.Holds (U : Multiset Rect) Z := by
  induction h with
  | nil => exact .zero
  | cons h _ ih => exact .cons h ih

def Ready (s : Store) (F : Multiset Box) : Prop :=
  ∃ Z A E, Multiset.Rel Rect.Holds s.pending.bag Z ∧ Credit s.tally A E ∧ Part F (Z+A+E)

namespace Ready
variable {s : Store} {F : Multiset Box}

theorem empty : Ready Store.empty 0 :=
  ⟨0,0,0,.zero,Credit.empty,Part.congr (by simp)⟩

theorem refine {G : Multiset Box} (h : Ready s F) (hp : Part G F) : Ready s G := by
  obtain ⟨Z,A,E,hz,hc,hm⟩ := h
  exact ⟨Z,A,E,hz,hc,hp.trans hm⟩

theorem log (h : Ready s F) {u : Rect} {r : Box} (hu : u.Holds r) :
    Ready (s.log u) (F+{r}) := by
  obtain ⟨Z,A,E,hz,hc,hp⟩ := h
  have hv : (Rect.ordered u.w u.h).Holds r.sorted := Rect.ordered_holds hu.1 hu.2
  have hs := hp.parallel (Part.sort r)
  unfold Store.log
  dsimp only
  split
  · refine ⟨r.sorted ::ₘ Z,A,E,?_,hc,hs.trans (Part.congr ?_)⟩
    · change Multiset.Rel Rect.Holds (s.pending.insert _).bag _
      rw [Heap.bag_insert]
      exact .cons hv hz
    · rw [← Multiset.singleton_add]; ac_rfl
  · obtain ⟨X,Y,hm,hy⟩ := hc.put hv (sorted_le r)
    refine ⟨Z,X,Y,hz,hy,hs.trans ?_⟩
    rw [add_assoc Z A,add_assoc Z,add_assoc Z]
    exact hm.extraLeft Z

theorem logList (h : Ready s F) {U : List Rect} {Z : Multiset Box}
    (hz : Multiset.Rel Rect.Holds (U : Multiset Rect) Z) :
    Ready (s.logList U) (F+Z) := by
  induction U generalizing F Z s with
  | nil =>
    have he : Z = 0 := Multiset.rel_zero_left.mp hz
    simpa only [Store.logList,he,add_zero,List.foldl_nil] using h
  | cons u U ih =>
    change Multiset.Rel Rect.Holds (u ::ₘ (U : Multiset Rect)) Z at hz
    obtain ⟨b,Z',hb,hz',he⟩ := Multiset.rel_cons_left.mp hz
    rw [he, ←Multiset.singleton_add, ←add_assoc]
    exact ih (h.log hb) hz'

theorem release {u : Rect} {a b : Heap} {t : Tally}
    (h : Ready ⟨.node u a b,t⟩ F) :
    ∃ r G, u.Holds r ∧ Part F ({r}+G) ∧ Ready ⟨a.merge b,t⟩ G := by
  obtain ⟨Z,A,E,hz,hc,hp⟩ := h
  change Multiset.Rel Rect.Holds (u ::ₘ (a.bag+b.bag)) Z at hz
  obtain ⟨r,Z',h1,h2,h3⟩ := Multiset.rel_cons_left.mp hz
  refine ⟨r,Z'+A+E,h1,hp.trans (Part.congr ?_),Z',A,E,?_,hc,Part.refl _⟩
  · rw [h3, ←Multiset.singleton_add]; ac_rfl
  · change Multiset.Rel Rect.Holds (a.merge b).bag _
    rwa [Heap.bag_merge]

private theorem settle (q : Heap) {t : Tally} {A E Z : Multiset Box}
    (hc : Credit t A E) (hz : Multiset.Rel Rect.Holds q.bag Z) :
    ∃ X Y, Part (Z+A+E) (X+Y) ∧ Credit (q.settle t) X Y := by
  induction q generalizing t A E Z with
  | empty =>
    have h0 : Z = 0 := Multiset.rel_zero_left.mp hz
    exact ⟨A,E,Part.congr (by simp [h0]),hc⟩
  | node u a b ia ib =>
    obtain ⟨r,Z',hr,hz',he⟩ := Multiset.rel_cons_left.mp hz
    obtain ⟨Za,Zb,hza,hzb,hzab⟩ := Multiset.rel_add_left.mp hz'
    obtain ⟨A₀,E₀,h₀,c₀⟩ := hc.put (Rect.ordered_holds hr.1 hr.2) (sorted_le r)
    obtain ⟨A₁,E₁,h₁,c₁⟩ := ia c₀ hza
    obtain ⟨X,Y,hm,hy⟩ := ib c₁ hzb
    refine ⟨X,Y,?_,hy⟩
    have p := ((Part.sort r).extraLeft (A+E)).trans h₀
    have p' := (p.extraLeft Za).trans ((Part.congr (add_assoc Za A₀ E₀).symm).trans h₁)
    have p'' := (p'.extraLeft Zb).trans ((Part.congr (add_assoc Zb A₁ E₁).symm).trans hm)
    refine (Part.congr ?_).trans p''
    rw [he,hzab,←Multiset.singleton_add]; ac_rfl

theorem finish (h : Ready s F) :
    ∃ A E, Part F (A+E) ∧ Credit s.done A E := by
  obtain ⟨Z,A,E,hz,hc,hp⟩ := h
  obtain ⟨X,Y,hm,hy⟩ := settle s.pending hc hz
  exact ⟨X,Y,hp.trans hm,hy⟩

end Ready
end HR.Fixed

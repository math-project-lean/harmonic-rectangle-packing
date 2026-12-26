import Interior
import P30.Price

/-! The two borders of a grid carry independent charges. Interior gaps
will either be retained as ports or bounded collectively. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset
variable {B B' : Boxes} {e e' : Entry} {r c a m lo hi extra w t z : ℕ}

def Cover (B : Boxes) (e : Entry) := ∃ x, Out B 0 0 x ∧ fee x = e

theorem Cover.empty : Cover 0 0 := by
  exact ⟨0,Out.id .zero,rfl⟩
theorem Cover.add (p : Cover B e) (q : Cover B' e') : Cover (B+B') (e+e') := by
  obtain ⟨x,h,rfl⟩ := p
  obtain ⟨y,g,rfl⟩ := q
  exact ⟨x+y,by simpa using h.parallel g,rfl⟩

theorem Cover.before (h : Cover B e) (p : Part B' B) : Cover B' e := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨x,h.before p,rfl⟩

theorem Cover.congr (p : Cover B e) (u : B=B') (v : e=e') : Cover B' e' := by
  rw [←u,←v];exact p

theorem Cover.sum {ι : Type*} {f : ι → HR.Box} {d : ι → Entry} (s : Finset ι)
    (p : ∀ i ∈ s, Cover {f i} (d i)) :
    Cover (s.val.map f) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cover.empty
  | @insert a s h ih =>
    rw [sum_insert h,insert_val_of_notMem h,Multiset.map_cons,← Multiset.singleton_add]
    exact (p a (mem_insert_self _ _)).add (ih fun i hi => p i (mem_insert_of_mem hi))

theorem Cover.batch {f : ℕ → HR.Box} {d : ℕ → Entry} (n : ℕ)
    (h : ∀ i<n, Cover {f i} (d i)) : Cover (P30.batch n f) (∑ i ∈ range n, d i) :=
  Cover.sum _ (fun i hi => h i (mem_range.mp hi))

def ticket (m hi extra t z : ℕ) :=
  billed (m*hi+extra) (m*hi) + (signFee t 0 - signFee z 0)

theorem Paid.cover {f : ℕ → HR.Box} (p : Paid m w lo hi extra t z)
    (h : Within f m w lo hi) (s : Envelope m f (whole t*scale) (slope t)) :
    Cover (batch m f) (ticket m hi extra t z) := by
  refine ⟨_,p.q.out h s,?_⟩
  rw [rates_split,fee_add,p.price]
  rfl

theorem Paid.single {b : HR.Box} (p : Paid 1 w lo hi extra t z)
    (h : b.h ≤ b.w) (hw : Q*b.w ≤ w) (hl : (lo:ℝ) ≤ Q*b.h) (hh : Q*b.h ≤ hi)
    (hu : w ≤ whole t*scale) : Cover {b} (ticket 1 hi extra t z) := by
  have a : Within (fun _ => b) 1 w lo hi :=
    ⟨fun _ _ => h,fun _ _ => hw,fun _ _ => hl,fun _ _ => hh⟩
  simpa [batch] using p.cover a (a.constant (by simpa using hu))

theorem Paid.sorted {b : HR.Box} {v : ℕ} (p : Paid 1 w lo hi extra t z)
    (hw : Q*b.w ≤ w) (hl : (lo:ℝ) ≤ Q*b.h) (hh : Q*b.h ≤ hi)
    (hv : (v:ℝ) ≤ Q*b.w) (ord : hi ≤ v) (hu : w ≤ whole t*scale) :
    Cover {b} (ticket 1 hi extra t z) :=
  p.single (le_of_mul_le_mul_left (hh.trans ((Nat.cast_le.mpr ord).trans hv)) Q_real_pos)
    hw hl hh hu

theorem fin_map {α : Type*} (f : ℕ → α) (m) :
    (univ : Finset (Fin m)).val.map (fun i : Fin m => f i.val) = (range m).val.map f := by
  refine Eq.trans (b:=((univ : Finset (Fin m)).val.map Fin.val).map f)
    (by rw [Multiset.map_map];rfl) ?_
  have he : List.ofFn (@Fin.val m) = List.range m := by
    apply List.ext_getElem <;> simp
  rw [Fin.univ_val_map,he,Multiset.coe_range,range_val]

theorem grid_part (labels : List ℕ) (X Y : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hlen : labels.length = r*c)
    (hpos : ∀ n ∈ labels, 0<n) (hmono : StrictMono labels.get)
    (hX : (∑ j ∈ range c, (HR.tile (Grid.labelAt labels r 0 j)).w) ≤ X)
    (hY : (∑ i ∈ range r, (HR.tile (Grid.labelAt labels r i 0)).h) ≤ Y) :
    let g := Grid.Layout.ofLabels r c labels X Y
    Grid.Valid g ∧ Part {⟨X,Y⟩} ((labels : Labels).map HR.tile + g.holes) := by
  obtain ⟨v,mv,ar⟩ := Grid.Layout.ofLabels_partition labels X Y hr hc hlen hpos hmono hX hY
  exact ⟨v,mv,by rw [ar,area_one];rfl⟩

theorem list_order {l : List ℕ} (h : l.Pairwise (· < ·)) : StrictMono l.get := by
  intro i j hij
  exact List.pairwise_iff_getElem.mp h _ _ i.isLt j.isLt hij

theorem labelIndex {i j : ℕ} (hi : i < r) (hj : j < c) : i+j*r < r*c := by
  have hx := Nat.mul_le_mul_right r hj
  rw [Nat.succ_mul] at hx
  rw [mul_comm r]
  omega

theorem fixed_room {x y : ℕ} {b : HR.Box}
    (h : (Rect.mk (Side.exact y) (Side.exact x)).Holds b) :
    b = ⟨(x:ℝ)/Q,(y:ℝ)/Q⟩ := by
  obtain ⟨⟨hl,hh⟩,⟨ll,lh⟩⟩ := h
  cases b
  congr 1
  · exact (eq_div_iff Q_real_pos.ne').mpr (by rw [mul_comm];exact le_antisymm hh hl)
  · exact (eq_div_iff Q_real_pos.ne').mpr (by rw [mul_comm];exact le_antisymm lh ll)
end P30

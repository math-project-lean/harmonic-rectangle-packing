import P30.CheckMosaic
import P30.PanelData

/-! The reservoir, the equal columns, and the rectangular cuts used
to extract each panel. All cuts are charged to explicit input ports. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

theorem plain {r : Rect} {V : Ports} (ok : possible r)
    (h : ∀ b, r.Holds b → Out {b} V 0 0) : Certified (listed V - signal r) := by
  have e : Certified (record {r} V 0 0) := make ok (by simp) h
  simpa only [record,listed_one,visits_zero,fee_zero,add_zero] using e

theorem lift_grid (r : Rect) (H : Side) (ok : possible r) (hh : H.lo≤H.hi)
    (h : H.hi ≤ r.w.lo) :
    Certified (signal ⟨Side.exact H.hi,r.h⟩ +
      signal (Rect.ordered r.h (r.w.sub H)) - signal r) := by
  rw [←listed_one,←listed_one,←listed_add]
  apply plain ok
  intro b hb
  let z := (H.hi:ℝ)/Q
  have he : (Side.exact H.hi).Holds z := Side.exact_holds _
  have hc : H.Holds z := by
    simp only [Side.Holds,z,mul_div_cancel₀ _ Q_real_pos.ne']
    exact ⟨Nat.cast_le.mpr hh,le_rfl⟩
  have h1 := Side.le_of_holds hc hb.1 h
  apply Out.before ((Part.swap b).trans (Part.splitH b.swap (Side.nonneg_of_holds he) h1))
  have e := (out_port (b:=⟨b.h,z⟩) (r:=⟨Side.exact H.hi,r.h⟩) ⟨hb.2,he⟩).parallel
    (out_ordered (r:=⟨b.h,b.w-z⟩) (Side.sub_holds hb.1 hc h1) hb.2)
  simpa [HR.Box.swap] using e

theorem split_equal (r : Rect) (v : Side) (n : ℕ)
    (ok : possible r) (hn : 0<n) (hl : n*v.lo ≤ r.h.lo) (hh : r.h.hi ≤ n*v.hi) :
    Certified (listed (Multiset.replicate n (Rect.mk r.w v)) - signal r) := by
  apply plain ok
  intro b hb
  have hpos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  let z := b.h/n
  have hv : v.Holds z := by
    change _ ≤ (Q:ℝ)*(b.h/n) ∧ (Q:ℝ)*(b.h/n) ≤ _
    rw [←mul_div_assoc,le_div_iff₀ hpos,div_le_iff₀ hpos,mul_comm (v.lo:ℝ),mul_comm (v.hi:ℝ)]
    exact ⟨le_trans (by exact_mod_cast hl) hb.2.1,le_trans hb.2.2 (by exact_mod_cast hh)⟩
  have he : (n:ℝ)*z=b.swap.w := mul_div_cancel₀ _ hpos.ne'
  apply Out.before ((Part.swap b).trans (Part.split_equal hn (Side.nonneg_of_holds hv) he))
  apply Out.id
  clear he hn hl hh hpos
  let a := Rect.mk r.w v
  let c := HR.Box.mk z b.w
  have e : a.Holds c := ⟨hv,hb.1⟩
  suffices ∀ k, Multiset.Rel Rect.Holds (Multiset.replicate k a) (Multiset.replicate k c)
    from this n
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ,Multiset.replicate_succ]
    exact .cons e ih

theorem turn_sorted (r : Rect) (ok : possible r) :
    Certified (signal (Rect.ordered r.w r.h) - signal r) := by
  rw [←listed_one]
  exact plain ok (fun _ hb => out_ordered hb.2 hb.1)

def plainTable (a b : Slab) : Sheet := {src:=a,dst:=b}
theorem plainValid {a b : Slab} (h : Certified (pins b-pins a)) :
    (plainTable a b).Valid := by
  simpa only [Sheet.Valid,Sheet.entry,plainTable,ends,bills,billed,rent_zero,fee_zero,
    Slab.eval_empty,sub_self,add_zero] using h

def doubleTable (x y h u v : ℕ) : Sheet :=
  plainTable ⟨1,x,y⟩ (Slab.join ⟨1,(side h).hi,x⟩ ⟨1,u,v⟩)

theorem doubleValid {x y h u v : ℕ} (ok : x<R ∧ y<R ∧ (side h).hi<2^80 ∧
    u<R ∧ v<R ∧ (side h).hi≤(side y).lo ∧
    port u v = Rect.ordered (side x) ((side y).sub (side h))) :
    (doubleTable x y h u v).Valid := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ok
  apply plainValid
  rw [show ∀ a b, pins (Slab.join a b)=pins a+pins b from fun a b => Slab.eval_join _ a b,
    pins_one (c.trans (by decide : 2^80<R)) a,pins_one d e,pins_one a b,g,
    port,Fields.exactSide c]
  exact lift_grid _ _ (port_possible _ _) (Nat.le_add_right ..) f

def piecesTable (x y v n : ℕ) := plainTable ⟨1,x,y⟩ ⟨n,repeatN n y,repeatN n v⟩
theorem piecesValid {x y v n : ℕ} (ok : x<R ∧ y<R ∧ v<R ∧ 0<n ∧
    n*(side v).lo ≤ (side x).lo ∧ (side x).hi ≤ n*(side v).hi) :
    (piecesTable x y v n).Valid := by
  obtain ⟨a,b,c,d,e,f⟩ := ok
  apply plainValid
  have eq : pins ⟨n,repeatN n y,repeatN n v⟩ =
      listed (Multiset.replicate n (port y v)) := by
    rw [pins_def]
    funext t
    rw [sum_apply,listed,Multiset.map_replicate,Multiset.sum_replicate]
    refine Eq.trans (b:=∑ _ ∈ range n, t.ports (port y v)) ?_ (by rw [sum_const,card_range])
    exact sum_congr rfl (fun i hi => by
      rw [rep_repeat _ b i (mem_range.mp hi),rep_repeat _ c i (mem_range.mp hi)];rfl)
  rw [eq,pins_one a b]
  exact split_equal _ _ n (port_possible x y) d e f

def turnTable (x y u v : ℕ) := plainTable ⟨1,x,y⟩ ⟨1,u,v⟩
theorem turnValid {x y u v : ℕ} (ok : x<R ∧ y<R ∧ u<R ∧ v<R ∧ port u v =
    Rect.ordered (side y) (side x)) : (turnTable x y u v).Valid := by
  obtain ⟨a,b,c,d,e⟩ := ok
  apply plainValid
  rw [pins_one a b,pins_one c d,e]
  exact turn_sorted _ (port_possible x y)

theorem slice_room {r : Rect} {x y : ℕ} (ok : possible r) (hx : x≤r.w.lo) (hy : y≤r.h.lo) :
    Certified ((signal ⟨Side.exact y,Side.exact x⟩ +
      signal (Rect.ordered (r.w.sub (Side.exact x)) (Side.exact y))) +
      signal ⟨r.h.sub (Side.exact y),r.w⟩ - signal r) := by
  rw [←listed_one,←listed_one,←listed_one,←listed_add,←listed_add]
  apply plain ok
  intro b hb
  let X := (x:ℝ)/Q
  let Y := (y:ℝ)/Q
  have w := Side.exact_holds x
  have h := Side.exact_holds y
  have fw := Side.le_of_holds w hb.1 hx
  have fh := Side.le_of_holds h hb.2 hy
  have top := Part.splitH b (Side.nonneg_of_holds h) fh
  have mid := Part.splitW ⟨b.w,Y⟩ (Side.nonneg_of_holds w) fw
  apply Out.before (top.trans (mid.extra _))
  have a := out_port (b:=⟨X,Y⟩) (r:=⟨Side.exact y,Side.exact x⟩) ⟨w,h⟩
  have c := out_ordered (r:=⟨b.w-X,Y⟩) h (Side.sub_holds hb.1 w fw)
  have d := out_port (b:=⟨b.w,b.h-Y⟩) (r:=⟨r.h.sub (Side.exact y),r.w⟩)
    ⟨hb.1,Side.sub_holds hb.2 h fh⟩
  simpa using (a.parallel c).parallel d
end P30

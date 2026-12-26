import P30.Registry
import HR.Start
import HR.Extension

/-! The interface to the genuine start partition and the unbounded extension.
The proof of the finite check needs only one additive identity. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def initialPorts : Ports := Start.P ::ₘ (Start.waiting : Multiset Rect)

def finishPort : Rect :=
  ⟨⟨8897694032363670725,10445119081470396069⟩,⟨8704265901225330057,8897694032363670725⟩⟩

theorem reserve {p : HR.Box} (hp : finishPort.Holds p) : ReservoirInput p := by
  rcases hp with ⟨⟨a,b⟩,⟨c,d⟩⟩
  norm_num [finishPort,Q] at a b c d
  have h : Real.sqrt T ≤ 11/1000000 := by
    rw [Real.sqrt_le_iff]; norm_num [T]
  have h' : 10/1000000 ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by norm_num) T_pos.le]; norm_num [T]
  refine ⟨by linarith only [a,h],by linarith only [b,c],by linarith only [d,h'],?_⟩
  apply le_trans (mul_le_mul (show p.w ≤ 736/100000000 by linarith only [b])
    (show p.h ≤ 864/100000000 by linarith only [d]) (by linarith only [c]) (by norm_num))
  norm_num [T]

private theorem lists {U : List Rect} {B : List HR.Box} (h : List.Forall₂ Rect.Holds U B) :
    Multiset.Rel Rect.Holds (U : Ports) (B : Boxes) := by
  induction h with
  | nil => exact Multiset.Rel.zero
  | cons a _ ih => exact Multiset.Rel.cons a ih

def limits : Tax := bill 0.010 0.006 (fun _ => 0.87)

def goal (c : Tax) : Entry :=
  signal finishPort - listed initialPorts + (endpoint 2000 - endpoint M) + fee c

theorem seed {c : Tax} (h : Certified (goal c)) (hc : c ≤ limits) :
    ∃ P A E, Seed P A E := by
  have h' : Certified (record initialPorts {finishPort} (Ico 2000 M).val c) := by
    rw [record,listed_one,visits_range _ _ (by decide)]
    exact h
  obtain ⟨p,U,st,hp,hU⟩ := Start.start
  have rel : Multiset.Rel Rect.Holds initialPorts (p ::ₘ (U : Boxes)) :=
    Multiset.Rel.cons hp (lists hU)
  have hpos : ∀ r ∈ ({finishPort} : Ports), 0 < (lowBox r).area := by
    intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    norm_num [lowBox,finishPort,Q,HR.Box.area]
  obtain ⟨F,A,E,fit,hr,ok,ch⟩ := (h'.out hpos rel).mono hc
  change Multiset.Rel Rect.Holds (finishPort ::ₘ 0) F at hr
  obtain ⟨P,G,r,hG,rfl⟩ := Multiset.rel_cons_left.mp hr
  have hz := Multiset.rel_zero_left.mp hG
  subst G
  refine ⟨P,A,E,⟨?_,reserve r,ok.1,?_,ok.2,ch 0,ch 1⟩⟩
  · rw [← Multiset.singleton_add] at fit
    rw [add_assoc] at st
    have hfit := st.trans (fit.extraLeft _)
    apply hfit.trans
    apply Part.congr
    have d : Disjoint (Ico 1 2000) (Ico 2000 M) := by
      rw [disjoint_left]
      intro i h1 h2
      exact (mem_Ico.mp h1).2.not_ge (mem_Ico.mp h2).1
    have he : startTiles =
        (Ico 1 2000).val.map HR.tile + (Ico 2000 M).val.map HR.tile := by
      unfold startTiles
      rw [← Multiset.map_add,← disjUnion_val _ _ d, disjUnion_eq_union,Ico_union_Ico_eq_Ico
        (by decide : 1 ≤ 2000) (by decide : 2000 ≤ M)]
    rw [he]
    change _ + (_ + ({P} : Boxes) + _ + _) = _
    ac_rfl
  · intro l hl
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl
    rw [hu,add_comm]
    exact ch (u+2)

theorem finish {c : Tax} (h : Certified (goal c)) (hc : c ≤ limits) :
    HarmonicPacking.UnitSquareQuestion := by
  obtain ⟨_,_,_,hs⟩ := seed h hc
  exact hs.extend

#print axioms finish
end P30

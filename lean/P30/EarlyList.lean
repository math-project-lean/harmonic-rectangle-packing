import P30.Early

noncomputable section
namespace P30
open HR HR.Fixed Finset

theorem map_holds {ι : Type*} (s : Multiset ι) (f : ι → Rect) (g : ι → HR.Box)
    (h : ∀ i, (f i).Holds (g i)) :
    Multiset.Rel Rect.Holds (s.map f) (s.map g) := by
  induction s using Multiset.induction_on with
  | empty => exact .zero
  | cons i s ih => rw [Multiset.map_cons,Multiset.map_cons];exact .cons (h i) ih

theorem index_border {r c : ℕ} (hr : 0<r) (hc : 0<c) (f : ℕ → Entry) :
    ∑ k ∈ range (r*c+1), f k =
    (∑ j ∈ range (c-1), ∑ i ∈ range (r-1), f (i+1+(j+1)*r)) +
    ((∑ i ∈ range r, f i) + ∑ j ∈ range c, f ((j+1)*r)) := by
  induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero => simp [sum_range_succ]
    | succ c =>
      have e := ih (Nat.succ_pos _)
      rw [Nat.add_sub_cancel] at e
      rw [show r*(c+1+1)+1=r*(c+1)+1+r by rw [Nat.mul_succ r (c+1)];omega,
          sum_range_add,e,Nat.add_sub_cancel,sum_range_succ (fun j => ∑ i ∈ range (r-1), f (i+1+(j+1)*r)) c,
          sum_range_succ (fun j => f ((j+1)*r)) (c+1)]
      have ext :
          (∑ i ∈ range r, f (r*(c+1)+1+i)) =
            (∑ i ∈ range (r-1), f (i+1+(c+1)*r)) + f ((c+1+1)*r) := by
        have a := sum_range_succ (fun i => f (r*(c+1)+1+i)) (r-1)
        rw [Nat.sub_add_cancel hr] at a
        rw [a,show r*(c+1)+1+(r-1)=(c+1+1)*r by rw [Nat.succ_mul (c+1),mul_comm r];omega]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [mul_comm r,show (c+1)*r+1+i=i+1+(c+1)*r by omega]
      rw [ext]
      abel

namespace Stair
variable (s : Stair)
def midPorts : Ports :=
  (univ : Finset (Fin (s.r-1) × Fin (s.c-1))).val.map
    (fun t => s.out (t.1.val+1+(t.2.val+1)*s.r))
def leftPorts : Ports := (univ : Finset (Fin s.r)).val.map (fun i => s.out i.val)
def topPorts : Ports := (univ : Finset (Fin s.c)).val.map (fun j => s.out ((j.val+1)*s.r))
def holes := s.midPorts + (s.leftPorts + s.topPorts)

theorem holes_sum (h : s.Check) : listed s.holes =
    ∑ k ∈ range (s.n+1), signal (s.out k) := by
  rw [holes,listed_add,listed_add,n,index_border h.hr h.hc]
  have e {α : Type} (u : Finset α) (f : α → Rect) :
      listed (u.val.map f) = ∑ a ∈ u, signal (f a) := by
    funext t
    rw [sum_apply,listed,Multiset.map_map];rfl
  simp only [midPorts,leftPorts,topPorts,e,Fintype.sum_prod_type]
  rw [sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun i => signal (s.out i)) s.r,
    Fin.sum_univ_eq_sum_range (fun j => signal (s.out ((j+1)*s.r))) s.c]
  have m (j : Fin (s.c-1)) := Fin.sum_univ_eq_sum_range
    (fun i => signal (s.out (i+1+(j.val+1)*s.r))) (s.r-1)
  simp_rw [m]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ∑ i ∈ range (s.r-1), signal (s.out (i+1+(j+1)*s.r))) (s.c-1)]

theorem visits_sum : visits (s.labels : Labels) =
    (∑ i ∈ range s.n, endpoint (s.a i)) -
    ∑ i ∈ range s.n, endpoint (s.a i+1) := by
  rw [←sum_sub_distrib]
  funext t
  rw [visits,labels,←Multiset.map_coe,Multiset.map_map,sum_apply,Multiset.coe_range,←range_val]
  rfl

theorem holds {u : ℝ} (h : s.Check) (xu : s.X.Holds u) :
    Multiset.Rel Rect.Holds s.holes ((s.grid u).holes.map HR.Box.sorted) := by
  rw [holes,Grid.Layout.holes,Multiset.map_add,Multiset.map_add,
    Multiset.map_map,Multiset.map_map,Multiset.map_map]
  apply Multiset.Rel.add
  · exact map_holds _ _ _ (fun t => h.middle_holds xu t.1.isLt t.2.isLt)
  apply Multiset.Rel.add
  · exact map_holds _ _ _ (fun i => h.left_holds xu i.isLt)
  · exact map_holds _ _ _ (fun j => h.top_holds xu j.isLt)

theorem certify (h : s.Check) :
    Certified ((∑ k ∈ range (s.n+1), signal (s.out k)) - signal s.room +
      ((∑ k ∈ range s.n, endpoint (s.a k)) - ∑ k ∈ range s.n, endpoint (s.a k+1))) := by
  rw [←s.holes_sum h,←s.visits_sum]
  suffices Certified (record {s.room} s.holes (s.labels : Labels) 0) by
    simpa only [record,listed_one,fee_zero,add_zero]
  apply make (possible_of_le h.xok le_rfl)
  · intro n hn
    exact h.labels_pos hn
  intro b hb
  have he : b.h = s.ht := by
    apply (eq_div_iff Q_real_pos.ne').mpr
    rw [mul_comm];exact le_antisymm hb.2.2 hb.2.1
  have op := (out_tile (s.labels : Labels)).parallel
    ((Out.id (s.holds h hb.1)).before (Part.allSorted _))
  simp only [zero_add,add_zero] at op
  have pr := (h.part hb.1).2
  have e : (⟨b.w,s.ht⟩ : HR.Box) = b := by rw [←he]
  rw [e] at pr
  exact op.before pr

#print axioms certify
end Stair
end P30

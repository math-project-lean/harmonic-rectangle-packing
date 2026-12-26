import P30.Panel

noncomputable section
namespace P30.Panel
open HR HR.Fixed Finset
variable (p : Panel)

def coreR (u v : ℕ) := (p.c+p.r*p.r)*(u-v)
def coreS (u v : ℕ) := p.r*p.r*(u-v)
def room := Rect.mk (Side.exact p.y) (Side.exact p.x)

theorem left_part :
    Part ((univ : Finset (Fin p.r)).val.map (fun i => (p.layout.leftGap i.val).dim))
      (batch p.r p.leftHole) := by
  unfold batch
  rw [←fin_map p.leftHole]
  exact Part.eachMap _ _ _ (fun _ _ => Part.swap _)

theorem holes_part : Part p.layout.holes (Bulk.middle p.layout +
    (batch p.r p.leftHole + batch p.c p.topHole)) := by
  unfold Grid.Layout.holes
  apply Part.parallel
  · apply (Part.allSorted _).trans
    apply Part.congr
    rw [Multiset.map_map];rfl
  · apply Part.parallel p.left_part
    exact Part.congr (fin_map p.topHole p.c)

variable {p} {u v : ℕ}
theorem Fit.middle (f : Fit p u v)
    (h : Bulk.Band p.layout (1/(p.b:ℝ)) (1/(p.a:ℝ))) :
    Cover (Bulk.middle p.layout) (billed (p.coreR u v) (p.coreS u v)) := by
  have diff : (Q:ℝ)*(1/(p.a:ℝ)-1/(p.b:ℝ)) ≤ ((u-v:ℕ):ℝ) := by
    rw [mul_sub]
    apply (sub_le_sub f.large' f.small').trans
    rw [sub_le_iff_le_add]
    exact_mod_cast (show u ≤ u-v+v by omega)
  have hd : 1/(p.a:ℝ)-1/(p.b:ℝ) ≤ T := by
    apply le_of_mul_le_mul_left _ Q_real_pos
    rw [scaled_T];exact diff.trans (Nat.cast_le.mpr f.spread)
  have bd (a b : ℕ) (e : a≤b) :
      (a:ℝ)*(1/(p.a:ℝ)-1/(p.b:ℝ)) ≤ ((b*(u-v):ℕ):ℝ)/Q := by
    rw [le_div_iff₀' Q_real_pos,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg a)).trans
      (by exact_mod_cast (Nat.mul_le_mul_right (u-v) e))
  obtain ⟨hr,hs⟩ := h.costs
  have z : p.r*(p.r-1)/2 ≤ p.r*p.r :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have a := hr.trans (bd _ _ (Nat.add_le_add (Nat.sub_le p.c 1) z))
  have b := hs.trans (bd _ _ ((min_le_right ..).trans z))
  refine ⟨rent (p.coreR u v) (p.coreS u v),?_,rfl⟩
  refine ⟨0,0,Bulk.middle p.layout,?_,.zero,⟨by simp,h.auxiliary hd⟩,?_⟩
  · simpa using Part.refl (Bulk.middle p.layout)
  intro i
  match i with
  | 0 => simpa [charge,rent,rates,bill,coreR] using a
  | 1 => simpa [charge,rent,rates,bill,coreS] using b
  | _+2 => simp [charge,rent,rates,bill,norm]

theorem visits_labels (p : Panel) : visits (p.labels : Labels) = endpoint p.a - endpoint p.b := by
  have h : (Ico p.a p.b).val = (p.labels : Labels) := by
    rw [Nat.Ico_eq_range',b,Nat.add_sub_cancel_left];rfl
  rw [← h,visits_range _ _ (by unfold b;omega)]

theorem Fit.panel {left top : Entry} (f : Fit p u v) (hx : p.foot 0 ≤ p.w)
    (l : Cover (batch p.r p.leftHole) left)
    (t : Cover (batch p.c p.topHole) top) :
    Certified (-signal p.room + (endpoint p.a - endpoint p.b) +
      (billed (p.coreR u v) (p.coreS u v) + (left+top))) := by
  obtain ⟨band,pr⟩ := f.panel_part hx
  have h := ((f.middle band).add (l.add t)).before p.holes_part
  obtain ⟨x,h,hx'⟩ := h
  have ok : Certified (record {p.room} 0 (p.labels : Labels) x) := by
    apply make (possible_of_le le_rfl le_rfl)
    · intro i hi
      exact f.start.trans_le (p.range_of_mem hi).1
    intro b hb
    rw [fixed_room hb]
    apply Out.before pr
    simpa using (out_tile (p.labels : Labels)).parallel h
  simpa only [record,listed_zero,listed_one,zero_sub,visits_labels,hx'] using ok
#print axioms Fit.panel
end P30.Panel

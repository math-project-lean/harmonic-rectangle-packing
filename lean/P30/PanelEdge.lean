import P30.PanelBody

/-! Estimates on the two exposed sides of a panel. In long panels
successive top heights are separated by at least r²/b². -/
noncomputable section
namespace P30.Panel
open HR HR.Fixed Finset
variable {p : Panel} {u v i j w lo hi extra t z : ℕ}

theorem Fit.spaced (f : Fit p u v) : Spaced p.c p.topHole p.a p.b p.r := by
  have ha : (0:ℝ)<p.a := Nat.cast_pos.mpr f.start
  refine ⟨f.start,f.rows,?_,?_⟩
  · intro i hi
    rw [p.top_width hi f.rows,←mul_div_assoc,mul_one]
    have e : p.a ≤ p.tag i := by unfold Panel.tag;omega
    exact (div_le_one (ha.trans_le (Nat.cast_le.mpr e))).mpr (Nat.cast_le.mpr e)
  intro i j hij hj
  have hi := hij.trans hj
  rw [p.top_height hj,p.top_height hi,sub_sub_sub_cancel_left,
    ←p.pillar_eq hi le_rfl,←p.pillar_eq hj le_rfl,
    Grid.Layout.yCoord,Grid.Layout.yCoord,←sum_sub_distrib,mul_sum]
  have h (k : ℕ) (hk : k∈range p.r) :
      ((j:ℝ)-i)*p.r ≤ (p.b:ℝ)^2*(p.layout.h k i-p.layout.h k j) := by
    have e := mem_range.mp hk
    rw [p.itemH e hi,p.itemH e hj]
    let a := (p.a:ℝ)+k+i*p.r+1
    let b := (p.a:ℝ)+k+j*p.r+1
    have pa : 0<a := by unfold a;positivity
    have pb : 0<b := by unfold b;positivity
    have amax : a ≤ p.b := by
      unfold a
      exact_mod_cast (show p.a+k+i*p.r+1 ≤ p.b by
        unfold Panel.b;have := labelIndex e hi;omega)
    have bmax : b ≤ p.b := by
      unfold b
      exact_mod_cast (show p.a+k+j*p.r+1 ≤ p.b by
        unfold Panel.b;have := labelIndex e hj;omega)
    have hprod : a*b≤(p.b:ℝ)^2 := by
      rw [pow_two];exact mul_le_mul amax bmax pb.le (by positivity)
    have pos : 0 ≤ ((j:ℝ)-i)*p.r/(a*b) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)) (by positivity))
        (by positivity)
    change _ ≤ (p.b:ℝ)^2*(1/a-1/b)
    rw [show 1/a-1/b = ((j:ℝ)-i)*p.r/(a*b) by
      rw [show ((j:ℝ)-i)*p.r = b-a by dsimp [a,b];ring]
      field_simp]
    exact (mul_div_cancel₀ _ (mul_pos pa pb).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right hprod pos)
  apply le_trans _ (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

structure TopCheck (p : Panel) (u v lo hi extra t z : ℕ) : Prop where
  paid : Paid p.c u lo hi extra t z
  low : lo+p.r*u ≤ p.y
  high : p.y ≤ hi+p.r*v
  order : hi ≤ v
  width : u ≤ whole t*scale
  slope : p.b^2 ≤ P30.slope t*p.a*p.r^2

theorem TopCheck.cover (d : TopCheck p u v lo hi extra t z) (f : Fit p u v) :
    Cover (batch p.c p.topHole) (ticket p.c hi extra t z) := by
  have bnd (j) (hj : j<p.c) :
      (lo:ℝ) ≤ Q*(p.topHole j).h ∧ Q*(p.topHole j).h ≤ hi := by
    rw [p.top_height hj,mul_sub,p.scaled_h]
    have h1 : (lo:ℝ)+((p.r*u:ℕ):ℝ) ≤ p.y := by exact_mod_cast d.low
    have h2 : (p.y:ℝ) ≤ hi+((p.r*v:ℕ):ℝ) := by exact_mod_cast d.high
    obtain ⟨h3,h4⟩ := f.column_bounds hj le_rfl
    constructor <;> linarith
  apply d.paid.cover
  · exact ⟨fun j hj => le_of_mul_le_mul_left (((bnd j hj).2.trans
        (Nat.cast_le.mpr d.order)).trans (f.top_bounds hj).1) Q_real_pos,
      fun j hj => (f.top_bounds hj).2,fun j hj => (bnd j hj).1,fun j hj => (bnd j hj).2⟩
  · exact f.spaced.envelope (f.large.trans (Nat.mul_le_mul_right _ d.width)) d.slope

structure LeftCheck (p : Panel) (v i w lo hi extra t z A L D : ℕ) : Prop where
  paid : Paid 1 w lo hi extra t z
  seriesOK : MomentCheck (p.a+i) p.r p.c (p.a+i+(p.c-1)*p.r) A L D
  low : lo+(A+1+D) ≤ p.x
  high : p.x ≤ hi+(A+L)
  order : hi ≤ v
  uniform : p.y ≤ w+(p.r-1)*v
  width : w ≤ whole t*scale

theorem LeftCheck.cover {A L D} (d : LeftCheck p v i w lo hi extra t z A L D)
    (f : Fit p u v) (ei : i<p.r) :
    p.foot i ≤ p.w ∧ Cover {p.leftHole i} (ticket 1 hi extra t z) := by
  have h1 : (lo:ℝ)+((A+1+D:ℕ):ℝ) ≤ p.x := by exact_mod_cast d.low
  have h2 : (p.x:ℝ) ≤ hi+((A+L:ℕ):ℝ) := by exact_mod_cast d.high
  have hp := d.seriesOK.holds
  change ((A+L:ℕ):ℝ) ≤ Q*p.foot i ∧ Q*p.foot i ≤ ((A+1+D:ℕ):ℝ) at hp
  have h3 : (p.y:ℝ) ≤ w+(((p.r-1)*v:ℕ):ℝ) := by exact_mod_cast d.uniform
  obtain ⟨h4,h5⟩ := f.left_bounds ei
  constructor
  · apply le_of_mul_le_mul_left _ Q_real_pos
    rw [p.scaled_w];linarith [hp.2,Nat.cast_nonneg (α:=ℝ) lo]
  · apply d.paid.sorted _ _ _ h4 d.order d.width
    · linarith
    · rw [p.left_height ei,mul_sub,p.scaled_w];linarith [hp.2]
    · rw [p.left_height ei,mul_sub,p.scaled_w];linarith [hp.1]

structure SingleCheck (p : Panel) (v j a b w lo hi extra t z : ℕ) : Prop where
  paid : Paid 1 w lo hi extra t z
  first : a=p.a+j*p.r+1
  last : b=a+p.r-1
  low : Q*p.r*(a+b) + lo*(2*a*b) ≤ p.y*(2*a*b)
  high : p.y*(a+b) ≤ hi*(a+b) + 2*Q*p.r
  order : hi ≤ v
  tag : Q ≤ w*(b-1)
  width : w ≤ whole t*scale

theorem SingleCheck.cover {a b} (d : SingleCheck p v j a b w lo hi extra t z)
    (f : Fit p u v) (ej : j<p.c) : Cover {p.topHole j} (ticket 1 hi extra t z) := by
  have ha : 0<a := by rw [d.first];omega
  have hb : 0<b := by rw [d.last];have := f.rows;omega
  have e : p.tag j = b-1 := by
    unfold Panel.tag;rw [d.last,d.first];have := f.rows;omega
  have ht : (0:ℝ)<p.tag j := by
    apply Nat.cast_pos.mpr;unfold Panel.tag;have := f.start;omega
  have eq : p.pillar j p.r = harmonic a p.r := by
    rw [pillar,series_one,d.first]
  have hp := harmonic_bounds (m:=p.r) ha
  rw [←d.last] at hp
  have ha' : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ)<b := Nat.cast_pos.mpr hb
  apply d.paid.sorted _ _ _ (f.top_bounds ej).1 d.order d.width
  · rw [p.top_width ej f.rows,←mul_div_assoc,mul_one,div_le_iff₀ ht,e]
    exact_mod_cast d.tag
  · rw [p.top_height ej,eq,mul_sub,p.scaled_h]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*a*b by positivity)
    have hl : (Q:ℝ)*p.r*(a+(b:ℝ))+lo*(2*(a:ℝ)*b) ≤ p.y*(2*(a:ℝ)*b) := by
      exact_mod_cast d.low
    linarith only [hl,mul_le_mul_of_nonneg_left hp.2 Q_real_pos.le]
  · rw [p.top_height ej,eq,mul_sub,p.scaled_h]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<a+(b:ℝ) by positivity)
    have hu : (p.y:ℝ)*(a+(b:ℝ)) ≤ hi*(a+(b:ℝ))+2*(Q:ℝ)*p.r := by
      exact_mod_cast d.high
    linarith only [hu,mul_le_mul_of_nonneg_left hp.1 Q_real_pos.le]
#print axioms SingleCheck.cover
end P30.Panel

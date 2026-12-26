import P30.Sharp
import P30.Payment

/-! One local assertion for a run of terminal top gaps. A separate,
length-one cut is used if the top itself will be filled again. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

variable {r : Rect} {a m e w lo hi p q extra u k d c A L D : ℕ}

structure EdgeCheck (r : Rect) (a m e w lo hi : ℕ) : Prop where
  start : 0 < a
  length : 0 < m
  stop : e = a+m
  width : Q ≤ w*a
  low : Q + lo*(a+1) ≤ r.h.lo*(a+1)
  high : r.h.hi*e ≤ Q + hi*e
  sort : hi*e ≤ Q

theorem EdgeCheck.within (h : EdgeCheck r a m e w lo hi) {B : HR.Box} (hb : r.Holds B) :
    Within (rowTop a B.h) m w lo hi := by
  have pa : (0:ℝ) < a := by exact_mod_cast h.start
  have pe : (0:ℝ) < e := by exact_mod_cast (show 0 < e by rw [h.stop]; exact Nat.add_pos_left h.start _)
  have high (i : ℕ) (ei : i < m) : Q * (rowTop a B.h i).h ≤ hi := by
    have hu : (a:ℝ)+i+1 ≤ e := by exact_mod_cast (show a+i+1 ≤ e by have := h.stop;omega)
    have hs : (r.h.hi:ℝ)*e ≤ Q+hi*(e:ℝ) := by exact_mod_cast h.high
    have h1 : (r.h.hi:ℝ)-(hi:ℝ) ≤ (Q:ℝ)/e := (le_div_iff₀ pe).mpr (by linarith only [hs])
    have hh := div_le_div_of_nonneg_left Q_real_pos.le (by positivity) hu
    change (Q:ℝ) * (B.h-1/((a:ℝ)+i+1)) ≤ _
    rw [mul_sub,← mul_div_assoc,mul_one]
    linarith only [h1,hh,hb.2.2]
  refine ⟨?_,?_,?_,high⟩
  · intro i ei
    apply le_of_mul_le_mul_left _ Q_real_pos
    apply (high i ei).trans
    change (hi:ℝ) ≤ (Q:ℝ)*(1/((a:ℝ)+i))
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    have hle : (a:ℝ)+i ≤ e := by exact_mod_cast (show a+i ≤ e by have := h.stop;omega)
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg hi)).trans (by exact_mod_cast h.sort)
  · intro i _
    change (Q:ℝ)*(1/((a:ℝ)+i)) ≤ w
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast h.width : (Q:ℝ) ≤ w*(a:ℝ))
      (mul_le_mul_of_nonneg_left (by simp) (by positivity))
  · intro i _
    have ht : (Q:ℝ)+lo*((a:ℝ)+1) ≤ (r.h.lo:ℝ)*((a:ℝ)+1) := by exact_mod_cast h.low
    have hu : (Q:ℝ)/((a:ℝ)+1) ≤ (r.h.lo:ℝ)-lo :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [ht])
    have hv : (Q:ℝ)/((a:ℝ)+i+1) ≤ (Q:ℝ)/((a:ℝ)+1) :=
      div_le_div_of_nonneg_left Q_real_pos.le (by positivity) (by simp)
    change _ ≤ (Q:ℝ)*(B.h-1/((a:ℝ)+i+1))
    rw [mul_sub,← mul_div_assoc,mul_one]
    linarith only [hu,hv,hb.2.1]

def closeEnd (last : Bool) (h w : Side) : Rect :=
  if last then Rect.ordered w h else ⟨h,w⟩

theorem end_out {B : HR.Box} {H W : Side} (hh : H.Holds B.h) (hw : W.Holds B.w)
    (t : Bool) : Out {B} {closeEnd t H W} 0 0 := by
  cases t
  · exact out_port ⟨hw,hh⟩
  · exact out_ordered hh hw

theorem gaps_eq (a m : ℕ) (H : ℝ) : gaps a m H = batch m (rowTop a H) := by
  have shape : (Ico a (a+m)).val = (range m).val.map (a+·) := by
    rw [Nat.Ico_eq_range',Nat.add_sub_cancel_left]
    change (↑(List.range' a m) : Multiset ℕ) = _
    rw [List.range'_eq_map_range]; rfl
  simp only [gaps,pieces,batch,shape,Multiset.map_map,Function.comp_def,rowTop,HR.tile,
    Nat.cast_add]
  rfl

theorem run_job (hr : possible r) (h : EdgeCheck r a m e w lo hi)
    (hw : MomentCheck a 1 m (e-1) A L D) (fit : A+1+D ≤ r.w.lo)
    (v : Quote m w lo hi p q extra (u*scale) (k*scale) (d*scale) c)
    (choice : m*w ≤ u*scale ∨ (w ≤ u*scale ∧ e^2 ≤ c*a)) (t : Bool) :
    Certified (signal (closeEnd t r.h (r.w.sub (momentSide A L D))) - signal r +
      (endpoint a - endpoint e) + (fee (rent (m*hi+extra) (m*hi)) + fee (cutPay p q u k d c))) := by
  have he := h.stop
  have eq : endpoint a - endpoint e = visits (Ico a e).val :=
    (visits_range _ _ (by omega)).symm
  rw [eq,←listed_one,←listed_one,←fee_add,←rates_split]
  apply make hr
  · intro i hi
    exact h.start.trans_le (mem_Ico.mp (mem_val.mp hi)).1
  intro B hb
  have wh := hw.holds
  rw [series_one] at wh
  have hfit := Side.le_of_holds wh hb.1 fit
  have u' := h.within hb
  have hq : Envelope m (rowTop a B.h) (u*scale) c := by
    rcases choice with he'|⟨hle,hc⟩
    · exact u'.constant he'
    · apply (row_spaced h.start m B.h).envelope
      · exact h.width.trans (Nat.mul_le_mul_right _ hle)
      · rw [←he];simpa using hc
  have payment := v.out u' hq
  rw [←gaps_eq] at payment
  have ht := end_out (B:=tail a m B) hb.2 (Side.sub_holds hb.1 wh hfit) t
  have op := ((out_tile (Ico a e).val).parallel payment).parallel ht
  simp only [zero_add,add_zero] at op
  apply Out.before _ op
  rw [he]
  apply Part.shelf
  · intro u0 hu
    obtain ⟨i,hi',rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨ha,hb'⟩ := mem_Ico.mp (mem_val.mp hi')
    have hmin := u'.low (i-a) (by omega)
    simp only [rowTop,Nat.cast_sub ha] at hmin
    rw [show (a:ℝ)+((i:ℝ)-a)+1 = (i:ℝ)+1 by ring] at hmin
    refine ⟨tile_good i,?_⟩
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((Nat.cast_nonneg lo).trans hmin) Q_real_pos)
  · exact hfit

theorem cut_job {z y : Side} (hr : possible r) (ha : 0 < a)
    (hw : z.Holds (HR.tile a).w) (hh : y.Holds (HR.tile a).h)
    (fit : z.hi ≤ r.w.lo) (fit' : y.hi ≤ r.h.lo) (t : Bool) :
    Certified (signal (Rect.ordered z (r.h.sub y)) +
      signal (closeEnd t r.h (r.w.sub z)) - signal r + (endpoint a - endpoint (a+1))) := by
  suffices Certified (record {r} ({Rect.ordered z (r.h.sub y)} + {closeEnd t r.h (r.w.sub z)})
      {a} 0) by simpa only [record,listed_add,listed_one,visits_one,fee_zero,add_zero]
  apply make hr (by simpa using ha)
  intro B h
  have ha' := Side.le_of_holds hh h.2 fit'
  have hw' := Side.le_of_holds hw h.1 fit
  let b : HR.Box := ⟨(HR.tile a).w,B.h-(HR.tile a).h⟩
  have top := out_ordered (r:=b) (Side.sub_holds h.2 hh ha') hw
  have e := end_out (B:=⟨B.w-(HR.tile a).w,B.h⟩) h.2 (Side.sub_holds h.1 hw hw') t
  have op := ((out_tile {a}).parallel top).parallel e
  simp only [zero_add,add_zero] at op
  apply Out.before _ op
  have z0 : Part {B} ({HR.tile a}+{b}+{⟨B.w-(HR.tile a).w,B.h⟩}) := by
    simpa [b] using Part.shelf {HR.tile a} (w:=B.w) (h:=B.h)
      (by simpa using And.intro (tile_good a) ha') (by simpa using hw')
  simpa using z0

#print axioms run_job
end P30

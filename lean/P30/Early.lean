import P30.Frame
import P30.Repeat

/-! A certificate for a grid with arbitrary increasing labels.
The index is i+j*r. Store the horizontal coordinate before the current
tile and the vertical coordinate just after it. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Stair where
  r : ℕ
  c : ℕ
  X : Side
  H : Side
  a : ℕ → ℕ
  w : ℕ → Side
  h : ℕ → Side
  x : ℕ → Side
  y : ℕ → Side
  out : ℕ → Rect

namespace Stair
variable (s : Stair)
def n := s.r*s.c
def labels := (List.range s.n).map s.a
def ht := (s.H.hi:ℝ)/Q
def grid (u : ℝ) := Grid.Layout.ofLabels s.r s.c s.labels u s.ht
def room : Rect := ⟨Side.exact s.H.hi,s.X⟩

def nextX (k : ℕ) := if k+s.r < s.n then s.x (k+s.r) else s.X
def beforeY (k : ℕ) := if k%s.r=0 then Side.exact 0 else s.y (k-1)

structure Check : Prop where
  hr : 0<s.r
  hc : 0<s.c
  xok : s.X.lo ≤ s.X.hi
  hok : s.H.lo ≤ s.H.hi
  height : (s.y (s.r-1)).hi ≤ s.H.hi
  pos : ∀ k<s.n, 0<s.a k
  order : ∀ k<s.n, 0<k → s.a (k-1)<s.a k
  width : ∀ k<s.n, (s.w k).Holds (HR.tile (s.a k)).w
  tall : ∀ k<s.n, (s.h k).Holds (HR.tile (s.a k)).h
  pushX : ∀ k<s.n, (s.x k).lo + (s.w k).hi = (s.nextX k).lo ∧
                   (s.x k).hi + (s.w k).lo = (s.nextX k).hi
  pushY : ∀ k<s.n, s.y k = (s.beforeY k).add (s.h k)
  left : ∀ i<s.r, s.out i = Rect.ordered (s.x i)
    (if i+1=s.r then s.H.sub (s.beforeY i) else s.h i)
  middle : ∀ i j, i<s.r-1 → j<s.c-1 →
    let k := (i+1)+(j+1)*s.r
    s.out k = Rect.ordered ((s.x k).sub (s.x (k-1)))
      ((s.y (k-s.r-1)).sub (s.y (k-1)))
  top : ∀ j<s.c, let k := (j+1)*s.r
    s.out k = Rect.ordered (s.w (k-1)) (s.H.sub (s.y (k-1)))

theorem length : s.labels.length = s.n := by simp [labels]
theorem at_index {i j} (hi : i<s.r) (hj : j<s.c) :
    Grid.labelAt s.labels s.r i j = s.a (i+j*s.r) := by
  have h : i+j*s.r < s.labels.length := by rw [s.length];exact labelIndex hi hj
  rw [Grid.labelAt,List.getElem?_eq_getElem h]
  simp [labels]
theorem before {i j} (hi : i<s.r) :
    s.beforeY (i+j*s.r) = if i=0 then Side.exact 0 else s.y (i+j*s.r-1) := by
  rw [beforeY,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

theorem height_value (h : s.H.lo ≤ s.H.hi) : s.H.Holds s.ht := by
  simp only [ht,Side.Holds,mul_div_cancel₀ _ Q_real_pos.ne']
  exact ⟨Nat.cast_le.mpr h,le_rfl⟩

namespace Check
variable {s} (h : s.Check) {u : ℝ} {i j : ℕ}
include h

theorem labels_pos {k} (hk : k ∈ s.labels) : 0 < k := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact h.pos _ (List.mem_range.mp hi)

theorem mono : StrictMono s.labels.get := by
  apply list_order
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [labels,List.getElem_map,List.getElem_range]
  rw [s.length] at hj
  clear hi
  induction j with
  | zero => omega
  | succ j ih =>
    have ht := h.order (j+1) hj (by omega)
    rw [Nat.add_sub_cancel] at ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e|e
    · rw [e];exact ht
    · exact (ih (by omega) e).trans ht

theorem x_coord (xu : s.X.Holds u) (hi : i<s.r) (hj : j<s.c) :
    (s.x (i+j*s.r)).Holds ((s.grid u).xCoord i j) := by
  have step (j) (hj : j<s.c)
      (ih : j+1<s.c → (s.x (i+(j+1)*s.r)).Holds ((s.grid u).xCoord i (j+1))) :
      (s.x (i+j*s.r)).Holds ((s.grid u).xCoord i j) := by
    have next : (s.nextX (i+j*s.r)).Holds ((s.grid u).xCoord i (j+1)) := by
      rw [nextX,show i+j*s.r+s.r=i+(j+1)*s.r by rw [Nat.succ_mul,add_assoc]]
      by_cases e : j+1<s.c
      · rw [ite_eq_left (show i+(j+1)*s.r<s.n from labelIndex hi e)]
        exact ih e
      · rw [show j+1=s.c by omega]
        have hy : ¬ i+s.c*s.r<s.n := by unfold n;rw [mul_comm s.r];omega
        rw [ite_eq_right hy,Grid.Layout.xCoord,Ico_self,sum_empty,sub_zero]
        exact xu
    have t := h.width _ (labelIndex hi hj)
    have he : (s.grid u).w i j = (HR.tile (s.a (i+j*s.r))).w := by
      rw [←s.at_index hi hj];rfl
    rw [←he] at t
    obtain ⟨hl,hu⟩ := h.pushX _ (labelIndex hi hj)
    have h1 := congrArg (fun k : ℕ => (k:ℝ)) hl
    have h2 := congrArg (fun k : ℕ => (k:ℝ)) hu
    simp only [Nat.cast_add] at h1 h2
    have h3 := congrArg (fun x => (Q:ℝ)*x) ((s.grid u).xCoord_step i j hj)
    rw [mul_sub] at h3
    constructor
    · linarith only [h1,next.1,t.2,h3]
    · linarith only [h2,next.2,t.1,h3]
  have hx : j≤s.c-1 := by omega
  clear hj
  induction hx using Nat.decreasingInduction with
  | self =>
    have := h.hc
    apply step _ (by omega)
    intro e
    omega
  | of_succ k hk ih =>
    apply step _ (by omega)
    exact fun _ => ih

theorem y_coord (u : ℝ) (hi : i<s.r) (hj : j<s.c) :
    (s.beforeY (i+j*s.r)).Holds ((s.grid u).yCoord i j) ∧
    (s.y (i+j*s.r)).Holds ((s.grid u).yCoord (i+1) j) := by
  induction i with
  | zero =>
    have yz : (s.beforeY (0+j*s.r)).Holds ((s.grid u).yCoord 0 j) := by
      rw [s.before hi,ite_eq_left rfl]
      simpa [Grid.Layout.yCoord] using Side.exact_zero_holds
    refine ⟨yz,?_⟩
    rw [h.pushY _ (labelIndex hi hj)]
    have t := h.tall _ (labelIndex hi hj)
    have he : (s.grid u).h 0 j = (HR.tile (s.a (0+j*s.r))).h := by
      rw [←s.at_index hi hj]; rfl
    rw [←he] at t
    have hy := (s.grid u).yCoord_step 0 j
    rw [show (s.grid u).yCoord (0+1) j = (s.grid u).yCoord 0 j + (s.grid u).h 0 j by
      linarith only [hy]]
    exact Side.add_holds yz t
  | succ i ih =>
    have yz : (s.beforeY (i+1+j*s.r)).Holds ((s.grid u).yCoord (i+1) j) := by
      rw [s.before hi,ite_eq_right (by omega : i+1≠0),
        show i+1+j*s.r-1 = i+j*s.r by omega]
      exact (ih (by omega)).2
    refine ⟨yz,?_⟩
    rw [h.pushY _ (labelIndex hi hj)]
    have t := h.tall _ (labelIndex hi hj)
    have he : (s.grid u).h (i+1) j = (HR.tile (s.a (i+1+j*s.r))).h := by
      rw [←s.at_index hi hj]; rfl
    rw [←he] at t
    have hy := (s.grid u).yCoord_step (i+1) j
    rw [show (s.grid u).yCoord (i+1+1) j = (s.grid u).yCoord (i+1) j + (s.grid u).h (i+1) j by
      linarith only [hy]]
    exact Side.add_holds yz t
theorem part (xu : s.X.Holds u) : Grid.Valid (s.grid u) ∧
    Part {⟨u,s.ht⟩} ((s.labels : Labels).map HR.tile+(s.grid u).holes) := by
  apply grid_part _ _ _ h.hr h.hc s.length (fun _ => h.labels_pos) h.mono
  · have e := Side.nonneg_of_holds (h.x_coord xu h.hr h.hc)
    rw [Grid.Layout.xCoord,Nat.Ico_zero_eq_range] at e
    exact sub_nonneg.mp e
  · have e := (h.y_coord u (show s.r-1<s.r by have := h.hr;omega) h.hc).2
    rw [zero_mul,add_zero,Nat.sub_add_cancel h.hr] at e
    exact Side.le_of_holds e (Side.exact_holds s.H.hi) h.height

theorem left_holds (xu : s.X.Holds u) (hi : i<s.r) :
    (s.out i).Holds ((s.grid u).leftGap i).dim.sorted := by
  rw [h.left _ hi]
  have hh := (h.part xu).1
  apply Rect.ordered_holds (x:=(s.grid u).xCoord i 0-0)
    (y:=(if i+1=s.r then s.ht else (s.grid u).yCoord (i+1) 0)-(s.grid u).yCoord i 0)
  · simpa only [zero_mul,add_zero,sub_zero] using h.x_coord xu hi h.hc
  · split
    next e =>
      have t := ((s.grid u).leftGap_inside hh hi).2.2.2.2.1
      change (s.grid u).yCoord i 0 ≤ if i+1=s.r then s.ht else (s.grid u).yCoord (i+1) 0 at t
      rw [ite_eq_left e] at t
      have k := (h.y_coord u hi h.hc).1
      rw [zero_mul,add_zero] at k
      exact Side.sub_holds (s.height_value h.hok) k t
    next =>
      rw [Grid.Layout.yCoord_step]
      have w := h.tall _ (labelIndex hi h.hc)
      rw [←s.at_index hi h.hc] at w
      rw [zero_mul,add_zero] at w
      exact w

theorem middle_holds (xu : s.X.Holds u) (hi : i<s.r-1) (hj : j<s.c-1) :
    (s.out (i+1+(j+1)*s.r)).Holds
      ((s.grid u).interiorGap (i+1) (j+1)).dim.sorted := by
  have hi' : i+1<s.r := by omega
  have hj' : j+1<s.c := by omega
  have v := (h.part xu).1
  have hyp := (h.y_coord u (show i<s.r by omega) (show j<s.c by omega)).2
  have hy := (h.y_coord u (show i<s.r by omega) hj').2
  rw [h.middle _ _ hi hj]
  rw [show i+1+(j+1)*s.r-1=i+(j+1)*s.r by omega,
      show i+1+(j+1)*s.r-s.r-1=i+j*s.r by rw [Nat.succ_mul];omega]
  exact Rect.ordered_holds
    (Side.sub_holds (h.x_coord xu hi' hj') (h.x_coord xu (by omega) hj')
      ((s.grid u).xCoord_mono_row v (Nat.le_succ _) hi'))
    (Side.sub_holds hyp hy ((s.grid u).yCoord_antitone_col v hi'.le (Nat.le_succ _) hj'))

theorem top_holds (xu : s.X.Holds u) (hj : j<s.c) :
    (s.out ((j+1)*s.r)).Holds ((s.grid u).topGap j).dim.sorted := by
  have hi : s.r-1<s.r := by have := h.hr;omega
  have hh := ((s.grid u).topGap_inside (h.part xu).1 hj).2.2.2.2.1
  have hy := (h.y_coord u hi hj).2
  rw [Nat.sub_add_cancel h.hr] at hy
  rw [h.top _ hj]
  rw [show (j+1)*s.r-1=s.r-1+j*s.r by rw [Nat.succ_mul];omega]
  apply Rect.ordered_holds (x:=(s.grid u).xCoord (s.r-1) (j+1) - (s.grid u).xCoord (s.r-1) j)
    (y:=s.ht-(s.grid u).yCoord s.r j)
  · rw [Grid.Layout.xCoord_step _ _ _ hj]
    have t := h.width _ (labelIndex hi hj)
    rw [←s.at_index hi hj] at t
    exact t
  · exact Side.sub_holds (s.height_value h.hok) hy hh
end Check
end Stair
end P30

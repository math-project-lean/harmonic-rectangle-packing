import P30.Frame

/-! Rectangular grids of consecutive labels in narrow columns. A grid
is specified by its first label, two counts and two exact scaled sizes. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

structure Panel where
  a : ℕ
  r : ℕ
  c : ℕ
  x : ℕ
  y : ℕ

namespace Panel
variable (p : Panel)
def b := p.a+p.r*p.c
def labels := List.range' p.a (p.r*p.c)
def w := (p.x:ℝ)/Q
def h := (p.y:ℝ)/Q
def layout := Grid.Layout.ofLabels p.r p.c p.labels p.w p.h
def leftHole (i : ℕ) := (p.layout.leftGap i).dim.swap
def topHole (j : ℕ) := (p.layout.topGap j).dim
def foot (i : ℕ) := series (p.a+i) p.r p.c
def pillar (j k : ℕ) := series (p.a+j*p.r+1) 1 k
def tag (j : ℕ) := p.a+(p.r-1)+j*p.r

structure Fit (u v : ℕ) : Prop where
  start : 0<p.a
  rows : 0<p.r
  columns : 0<p.c
  large : Q ≤ u*p.a
  small : v*p.b ≤ Q
  room : p.r*u ≤ p.y
  spread : u-v ≤ ticks

theorem length : p.labels.length = p.r*p.c := by simp [labels]
theorem pairwise : p.labels.Pairwise (· < ·) := List.pairwise_lt_range'
theorem range_of_mem {n} (hn : n ∈ p.labels) : p.a ≤ n ∧ n < p.b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hn
  rw [one_mul];unfold b;omega
theorem address {i j} (hi : i<p.r) (hj : j<p.c) :
    Grid.labelAt p.labels p.r i j = p.a+i+j*p.r := by
  have e : i+j*p.r < p.labels.length := p.length.symm ▸ labelIndex hi hj
  rw [Grid.labelAt,List.getElem?_eq_getElem e]
  simp [labels,List.getElem_range',add_assoc]

theorem itemW {i j} (hi : i<p.r) (hj : j<p.c) :
    p.layout.w i j = 1/((p.a:ℝ)+i+j*p.r) := by
  change (HR.tile (Grid.labelAt p.labels p.r i j)).w = _
  rw [p.address hi hj];simp [HR.tile]

theorem itemH {i j} (hi : i<p.r) (hj : j<p.c) :
    p.layout.h i j = 1/((p.a:ℝ)+i+j*p.r+1) := by
  change (HR.tile (Grid.labelAt p.labels p.r i j)).h = _
  rw [p.address hi hj];simp [HR.tile]

theorem foot_eq {i} (hi : i<p.r) :
    (∑ j ∈ range p.c, p.layout.w i j) = p.foot i := by
  unfold foot series
  apply sum_congr rfl
  intro j hj
  rw [p.itemW hi (mem_range.mp hj),Nat.cast_add]

theorem pillar_eq {j k} (hj : j<p.c) (hk : k≤p.r) :
    p.layout.yCoord k j = p.pillar j k := by
  unfold Grid.Layout.yCoord pillar series
  apply sum_congr rfl
  intro i hi
  rw [p.itemH ((mem_range.mp hi).trans_le hk) hj]
  push_cast
  congr 1
  ring

theorem left_height {i} (hi : i<p.r) : (p.leftHole i).h = p.w-p.foot i := by
  change p.layout.xCoord i 0-0 = _
  rw [sub_zero,Grid.Layout.xCoord,Nat.Ico_zero_eq_range,p.foot_eq hi];rfl

theorem left_width {i} (hi : i<p.r) (hc : 0<p.c) :
    (p.leftHole i).w = if i+1=p.r then p.h-p.pillar 0 i else p.layout.h i 0 := by
  change (if i+1=p.r then p.h else p.layout.yCoord (i+1) 0)-p.layout.yCoord i 0 = _
  split
  · rw [p.pillar_eq hc hi.le]
  · exact p.layout.yCoord_step _ _

theorem top_width {j} (hj : j<p.c) (hr : 0<p.r) :
    (p.topHole j).w = 1/(p.tag j:ℝ) := by
  change p.layout.xCoord (p.r-1) (j+1)-p.layout.xCoord (p.r-1) j = _
  rw [p.layout.xCoord_step _ _ hj,p.itemW (by omega) hj]
  simp [tag]

theorem top_height {j} (hj : j<p.c) :
    (p.topHole j).h = p.h - p.pillar j p.r := by
  change p.h - p.layout.yCoord p.r j = _
  rw [p.pillar_eq hj le_rfl]

theorem scaled_w : (Q:ℝ)*p.w = p.x := mul_div_cancel₀ _ Q_real_pos.ne'
theorem scaled_h : (Q:ℝ)*p.h = p.y := mul_div_cancel₀ _ Q_real_pos.ne'

namespace Fit
variable {p} {u v i j : ℕ} (f : Fit p u v)
include f

theorem large' : Q*(1/(p.a:ℝ)) ≤ u := by
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr f.start)]
  exact_mod_cast f.large

theorem small' : (v:ℝ) ≤ Q*(1/(p.b:ℝ)) := by
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr (by unfold b;have := f.start;omega))]
  exact_mod_cast f.small

theorem hBounds (hi : i<p.r) (hj : j<p.c) :
    (v:ℝ) ≤ Q*p.layout.h i j ∧ Q*p.layout.h i j ≤ u := by
  have h0 : (0:ℝ)<p.a := by exact_mod_cast f.start
  have e : (p.a:ℝ)+i+j*p.r+1 ≤ p.b := by
    exact_mod_cast (show p.a+i+j*p.r+1≤p.b by unfold b;have := labelIndex hi hj;omega)
  rw [p.itemH hi hj]
  constructor
  · exact f.small'.trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) e) Q_real_pos.le)
  · exact (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le h0 (show (p.a:ℝ) ≤ (p.a:ℝ)+i+j*p.r+1 by
        have : (0:ℝ) ≤ j*p.r := by positivity
        linarith [Nat.cast_nonneg (α:=ℝ) i])) Q_real_pos.le).trans f.large'

theorem top_bounds (hj : j<p.c) :
    (v:ℝ) ≤ Q*(p.topHole j).w ∧ Q*(p.topHole j).w ≤ u := by
  rw [p.top_width hj f.rows]
  have ha : 0 < p.tag j := by unfold tag;have := f.start;omega
  have h0 : p.a ≤ p.tag j := by unfold tag;omega
  have he : p.tag j < p.b := by
    unfold tag b
    have := labelIndex (show p.r-1<p.r by have := f.rows;omega) hj
    omega
  exact ⟨f.small'.trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr he.le)) Q_real_pos.le),
    (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr f.start) (Nat.cast_le.mpr h0))
        Q_real_pos.le).trans f.large'⟩

theorem column_bounds {k} (hj : j<p.c) (hk : k≤p.r) :
    ((k*v:ℕ):ℝ) ≤ Q*p.pillar j k ∧ Q*p.pillar j k ≤ ((k*u:ℕ):ℝ) := by
  rw [←p.pillar_eq hj hk,Grid.Layout.yCoord,mul_sum]
  constructor
  · have h := sum_le_sum (s:=range k) (fun i hi =>
      (f.hBounds ((mem_range.mp hi).trans_le hk) hj).1)
    simpa [sum_const] using h
  · have h := sum_le_sum (s:=range k) (fun i hi =>
      (f.hBounds ((mem_range.mp hi).trans_le hk) hj).2)
    simpa [sum_const] using h

theorem left_bounds (hi : i<p.r) :
    (v:ℝ) ≤ Q*(p.leftHole i).w ∧
    Q*(p.leftHole i).w + (((p.r-1)*v:ℕ):ℝ) ≤ p.y := by
  have hv : v ≤ u := Nat.cast_le.mp
    ((f.hBounds f.rows f.columns).1.trans (f.hBounds f.rows f.columns).2)
  have hq : u+(p.r-1)*u ≤ p.y := by
    rw [add_comm,←Nat.succ_mul,show (p.r-1).succ=p.r by have := f.rows;omega];exact f.room
  have hq' : (u:ℝ)+(((p.r-1)*u:ℕ):ℝ) ≤ p.y := by exact_mod_cast hq
  rw [p.left_width hi f.columns]
  split
  next e =>
    rw [mul_sub,p.scaled_h,show p.r-1=i by omega]
    rw [show p.r-1=i by omega] at hq'
    have h := f.column_bounds f.columns hi.le
    have : (v:ℝ) ≤ u := by exact_mod_cast hv
    constructor <;> linarith [h.1,h.2]
  next =>
    have h := f.hBounds hi f.columns
    exact ⟨h.1,(add_le_add h.2 (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hv))).trans hq'⟩

theorem panel_part (hx : p.foot 0 ≤ p.w) :
    HR.Bulk.Band p.layout (1/(p.b:ℝ)) (1/(p.a:ℝ)) ∧
    Part {⟨p.w,p.h⟩} ((p.labels : Labels).map HR.tile + p.layout.holes) := by
  have hy : p.pillar 0 p.r ≤ p.h := by
    apply le_of_mul_le_mul_left _ Q_real_pos
    rw [p.scaled_h]
    exact (f.column_bounds f.columns le_rfl).2.trans (Nat.cast_le.mpr f.room)
  rw [←p.pillar_eq f.columns le_rfl] at hy
  rw [←p.foot_eq f.rows] at hx
  obtain ⟨h1,h2⟩ := grid_part p.labels p.w p.h f.rows f.columns p.length
    (fun n hn => f.start.trans_le (p.range_of_mem hn).1) (list_order p.pairwise) hx hy
  exact ⟨HR.Bulk.labels_band h1 p.length p.pairwise f.start
    (fun n hn => p.range_of_mem hn),h2⟩
end Fit
end Panel
end P30

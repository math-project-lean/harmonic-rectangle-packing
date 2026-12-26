import HR.GridPacking
import HR.Seed

/-!
Interior holes in a column-major grid. We keep the shape of every hole as
a mathematical multiset but charge the entire grid by two endpoint estimates.
-/
noncomputable section
namespace HR.Bulk
open Finset
variable {r c : ℕ}

abbrev Index (r c : ℕ) := Fin (r-1) × Fin (c-1)
def gap (g : Grid.Layout r c) (i j : ℕ) :=
  (g.interiorGap (i+1) (j+1)).dim
def middle (g : Grid.Layout r c) : Multiset Box :=
  (univ : Finset (Index r c)).val.map (fun t => (gap g t.1 t.2).sorted)
def border (g : Grid.Layout r c) : Multiset Box :=
  ((univ : Finset (Fin r)).val.map (fun i => (g.leftGap i.val).dim) +
    (univ : Finset (Fin c)).val.map (fun j => (g.topGap j.val).dim)).map Box.sorted

theorem split_holes (g : Grid.Layout r c) :
    g.holes.map Box.sorted = middle g + border g := by
  rw [Grid.Layout.holes, Multiset.map_add, Multiset.map_map]
  rfl

/-- The width in the last row bounds the first width in the next column.
This is a consequence of the label order, stronger than coordinate monotonicity. -/
structure Band (g : Grid.Layout r c) (l u : ℝ) : Prop where
  valid : Grid.Valid g
  wlo : ∀ i j, i < r → j < c → l ≤ g.w i j
  whi : ∀ i j, i < r → j < c → g.w i j ≤ u
  hlo : ∀ i j, i < r → j < c → l ≤ g.h i j
  hhi : ∀ i j, i < r → j < c → g.h i j ≤ u
  next : ∀ j, j+1 < c → g.w 0 (j+1) ≤ g.w (r-1) j
  vert : ∀ i j, i+1 < r → j < c → g.w (i+1) j < g.w i j
  horiz : ∀ i j, i < r → j+1 < c → g.h i (j+1) < g.h i j

namespace Band
variable {g : Grid.Layout r c} {l u : ℝ} (h : Band g l u)
include h

theorem pos {i j : ℕ} (hi : i < r-1) (hj : j < c-1) :
    0 < (gap g i j).w ∧ 0 < (gap g i j).h := by
  have hi' : i+1 < r := by omega
  have hj' : j+1 < c := by omega
  simp only [gap, Grid.Box.dim, Grid.Box.width, Grid.Box.height,
    Grid.Layout.interiorGap, Nat.add_sub_cancel, sub_pos]
  constructor
  · unfold Grid.Layout.xCoord
    apply sub_lt_sub_left
    apply sum_lt_sum
    · exact fun k hk => (h.vert i k hi' (mem_Ico.mp hk).2).le
    · exact ⟨j+1,mem_Ico.mpr ⟨le_rfl,hj'⟩,h.vert i (j+1) hi' hj'⟩
  · unfold Grid.Layout.yCoord
    apply sum_lt_sum
    · exact fun k hk => (h.horiz k j ((mem_range.mp hk).trans hi') hj').le
    · exact ⟨i,mem_range.mpr (by omega),h.horiz i j (by omega) hj'⟩

private theorem span (j : ℕ) (hj : j < c) :
    g.xCoord (r-1) j - g.xCoord 0 j ≤ g.w 0 j - l := by
  have hr := h.valid.rows_pos
  have hle : j ≤ c-1 := by omega
  clear hj
  induction hle using Nat.decreasingInduction with
  | self =>
    have he : ∀ i, g.xCoord i c = g.X := by intro i; simp [Grid.Layout.xCoord]
    have hc := h.valid.cols_pos
    have h₁ := g.xCoord_step 0 (c-1) (by omega)
    have h₂ := g.xCoord_step (r-1) (c-1) (by omega)
    rw [show c-1+1=c by omega, he] at h₁ h₂
    linarith only [h₁,h₂,h.wlo (r-1) (c-1) (by omega) (by omega)]
  | of_succ k hk ih =>
    linarith only [g.xCoord_step 0 k (by omega),g.xCoord_step (r-1) k (by omega),
      ih,h.next k (by omega)]

theorem column {j : ℕ} (hj : j < c-1) :
    (∑ i ∈ range (r-1), (gap g i j).w) ≤ u-l := by
  have hj' : j+1 < c := by omega
  simp only [gap, Grid.Box.dim, Grid.Box.width, Grid.Layout.interiorGap, Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => g.xCoord i (j+1))]
  exact (h.span (j+1) hj').trans (sub_le_sub (h.whi 0 _ h.valid.rows_pos hj') le_rfl)

theorem row {i : ℕ} (hi : i < r-1) :
    (∑ j ∈ range (c-1), (gap g i j).h) ≤ ((i+1:ℕ):ℝ)*(u-l) := by
  simp only [gap, Grid.Box.dim, Grid.Box.height, Grid.Layout.interiorGap, Nat.add_sub_cancel]
  rw [sum_range_sub' (g.yCoord (i+1)), Grid.Layout.yCoord, Grid.Layout.yCoord, ← sum_sub_distrib]
  have hc := h.valid.cols_pos
  calc
    _ ≤ ∑ _k ∈ range (i+1), (u-l) := by
      apply sum_le_sum
      intro k hk
      have hkr := (mem_range.mp hk).trans (show i+1 < r by omega)
      exact sub_le_sub (h.hhi k 0 hkr hc) (h.hlo k (c-1) hkr (by omega))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem both :
    (∑ t : Index r c, (gap g t.1 t.2).w) ≤ ((c-1:ℕ):ℝ)*(u-l) ∧
    (∑ t : Index r c, (gap g t.1 t.2).h) ≤ ((r*(r-1)/2:ℕ):ℝ)*(u-l) := by
  constructor
  · rw [Fintype.sum_prod_type,sum_comm]
    calc
      _ ≤ ∑ _j : Fin (c-1), (u-l) := by
        refine sum_le_sum (fun j _ => ?_)
        rw [Fin.sum_univ_eq_sum_range (fun i => (gap g i j).w) (r-1)]
        exact h.column j.isLt
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i : Fin (r-1), ((i.val+1:ℕ):ℝ)*(u-l) := by
        refine sum_le_sum (fun i _ => ?_)
        rw [Fin.sum_univ_eq_sum_range (fun j => (gap g i j).h) (c-1)]
        exact h.row i.isLt
      _ = _ := by
        have he : (∑ i : Fin (r-1), (i.val+1)) = r*(r-1)/2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => i+1) (r-1), ← sum_range_id]
          have hr := h.valid.rows_pos
          have ht := sum_range_succ' (fun i : ℕ => i) (r-1)
          rw [show r-1+1=r by omega, add_zero] at ht
          exact ht.symm
        rw [← sum_mul, ← Nat.cast_sum, he]

theorem auxiliary (hd : u-l ≤ T) : ∀ e ∈ middle g, Row e := by
  intro e he
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Multiset.mem_map.mp he
  have hp := h.pos i.isLt j.isLt
  have hw : (gap g i j).w ≤ u-l :=
    (single_le_sum (f:=fun k => (gap g k j).w)
      (fun k hk => (h.pos (mem_range.mp hk) j.isLt).1.le)
      (mem_range.mpr i.isLt)).trans (h.column j.isLt)
  exact ⟨lt_min hp.1 hp.2,(min_le_left _ _).trans (le_max_left _ _),
    (min_le_left _ _).trans (hw.trans hd)⟩

theorem costs :
    longSum (middle g) ≤ (((c-1) + r*(r-1)/2 : ℕ):ℝ)*(u-l) ∧
    shortSum (middle g) ≤ ((min (c-1) (r*(r-1)/2) : ℕ):ℝ)*(u-l) := by
  obtain ⟨hw,hh⟩ := h.both
  have hdiff : 0 ≤ u-l := sub_nonneg.mpr <|
    (h.wlo 0 0 h.valid.rows_pos h.valid.cols_pos).trans
      (h.whi 0 0 h.valid.rows_pos h.valid.cols_pos)
  simp only [longSum,shortSum,middle,Multiset.map_map, Function.comp_def,Box.sorted,
    Nat.cast_add,add_mul,Nat.cast_min,min_mul_of_nonneg _ _ hdiff]
  constructor
  · refine le_trans ?_ (add_le_add hw hh)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have hp := h.pos t.1.isLt t.2.isLt
    exact max_le (le_add_of_nonneg_right hp.2.le) (le_add_of_nonneg_left hp.1.le)
  · exact le_min ((sum_le_sum fun _ _ => min_le_left _ _).trans hw)
      ((sum_le_sum fun _ _ => min_le_right _ _).trans hh)
end Band

/-- Build the endpoint hypotheses directly from the ordered list. -/
theorem labels_band {a b : ℕ} {ns : List ℕ} {X Y : ℝ}
    (v : Grid.Valid (Grid.Layout.ofLabels r c ns X Y))
    (hlen : ns.length = r*c) (hord : ns.Pairwise (· < ·))
    (ha : 0 < a) (hrange : ∀ n ∈ ns, a ≤ n ∧ n < b) :
    Band (Grid.Layout.ofLabels r c ns X Y) (1/(b:ℝ)) (1/(a:ℝ)) := by
  have idx {i j : ℕ} (hi : i < r) (hj : j < c) : i+j*r < ns.length := by
    have hle := Nat.mul_le_mul_right r hj
    rw [Nat.succ_mul] at hle
    rw [hlen, Nat.mul_comm r]
    omega
  have mem {i j : ℕ} (hi : i < r) (hj : j < c) : Grid.labelAt ns r i j ∈ ns := by
    rw [Grid.labelAt,List.getElem?_eq_getElem (idx hi hj)]
    exact List.getElem_mem _
  have mono {i j k m : ℕ} (hi : i < r) (hj : j < c) (hk : k < r) (hm : m < c)
      (hlt : i+j*r < k+m*r) : Grid.labelAt ns r i j < Grid.labelAt ns r k m := by
    simp only [Grid.labelAt,List.getElem?_eq_getElem (idx hi hj),
      List.getElem?_eq_getElem (idx hk hm), Option.getD_some]
    exact List.pairwise_iff_getElem.mp hord _ _ _ _ hlt
  have lower {i j : ℕ} (hi : i < r) (hj : j < c) :
      (a:ℝ) ≤ (Grid.labelAt ns r i j:ℝ) := Nat.cast_le.mpr (hrange _ (mem hi hj)).1
  have upper {i j : ℕ} (hi : i < r) (hj : j < c) :
      (Grid.labelAt ns r i j:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (hrange _ (mem hi hj)).2
  have hpos : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have pos {i j : ℕ} (hi : i < r) (hj : j < c) :
      0 < (Grid.labelAt ns r i j:ℝ) := hpos.trans_le (lower hi hj)
  have hr := v.rows_pos
  refine ⟨v,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Grid.Layout.ofLabels,tile]
  · intro i j hi hj
    exact one_div_le_one_div_of_le (pos hi hj) (by linarith only [upper hi hj])
  · intro i j hi hj
    exact one_div_le_one_div_of_le hpos (lower hi hj)
  · intro i j hi hj
    exact one_div_le_one_div_of_le (by linarith only [pos hi hj]) (upper hi hj)
  · intro i j hi hj
    exact one_div_le_one_div_of_le hpos (by linarith only [lower hi hj])
  · intro j hj
    have hlt := mono (i:=r-1) (j:=j) (by omega) (by omega) hr hj (by rw [Nat.succ_mul]; omega)
    exact one_div_le_one_div_of_le (pos (by omega) (by omega)) (Nat.cast_le.mpr hlt.le)
  · intro i j hi hj
    have hlt := mono (i:=i) (by omega) hj hi hj (by omega)
    exact one_div_lt_one_div_of_lt (pos (by omega) hj) (Nat.cast_lt.mpr hlt)
  · intro i j hi hj
    have hlt := mono (j:=j) hi (by omega) hi hj (by rw [Nat.succ_mul]; omega)
    exact one_div_lt_one_div_of_lt (by linarith only [pos hi (j:=j) (by omega)])
      (add_lt_add_left (Nat.cast_lt.mpr hlt) _)

end HR.Bulk

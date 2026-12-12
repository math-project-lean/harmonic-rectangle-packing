import HR.CoreGrid
import HR.Fixed
import HR.GridPacking

open Finset
open scoped BigOperators

namespace HR.GridFixed

open HR.Fixed

private theorem label_eq_list (r : ℕ) (labels : Array ℕ) (i j : ℕ) :
    label r labels i j = HR.Grid.labelAt labels.toList r i j := by
  simp [label, HR.Grid.labelAt]

theorem sumSides_holds {f : ℕ → Side} {u : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, (f k).Holds (u k)) :
    (sumSides f n).Holds (∑ k ∈ range n, u k) := by
  induction n with
  | zero => simpa [sumSides] using Side.exact_zero_holds
  | succ n ih =>
    simp only [sumSides, sum_range_succ]
    exact Side.add_holds (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

private theorem sum_shift (f : ℕ → ℝ) (j n : ℕ) :
    (∑ k ∈ range n, f (j + k)) = ∑ k ∈ Ico j (j + n), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_succ, sum_Ico_succ_top (Nat.le_add_right j n), ih]

def widthSum (r c : ℕ) (labels : Array ℕ) (i j : ℕ) : Side :=
  sumSides (fun k => (Rect.tile (label r labels i (j + k))).w) (c - j)

def xCoord (r c : ℕ) (labels : Array ℕ) (X : Side) (i j : ℕ) : Side :=
  X.sub (widthSum r c labels i j)

/-- Integer and finite-list conditions used to certify that the strip fits. -/
def Check (r c : ℕ) (labels : Array ℕ) (X Y : Side) : Prop :=
  0 < r ∧ 0 < c ∧ labels.size = r * c ∧
    labels.toList.all (fun n => decide (0 < n)) = true ∧
    labels.toList.IsChain (· < ·) ∧
    (widthSum r c labels 0 0).hi ≤ X.lo ∧ (yCoord r labels r 0).hi ≤ Y.lo

instance (r c : ℕ) (labels : Array ℕ) (X Y : Side) : Decidable (Check r c labels X Y) := by
  unfold Check
  infer_instance

def check (r c : ℕ) (labels : Array ℕ) (X Y : Side) : Bool :=
  decide (Check r c labels X Y)

private abbrev GapIndex (r c : ℕ) :=
  Sum (Fin (r - 1) × Fin (c - 1)) (Sum (Fin r) (Fin c))

private def gapIndices (r c : ℕ) : List (GapIndex r c) :=
  List.ofFn (fun k : Fin ((r - 1) * (c - 1)) => .inl (finProdFinEquiv.symm k)) ++
    (List.ofFn (fun i : Fin r => .inr (.inl i)) ++ List.ofFn (fun j : Fin c => .inr (.inr j)))

private def gap (r c : ℕ) (labels : Array ℕ) (X Y : Side) : GapIndex r c → Rect
  | .inl (i, j) =>
    let a := xCoord r c labels X (i.val + 1) (j.val + 1)
    let b := xCoord r c labels X i.val (j.val + 1)
    let u := yCoord r labels (i.val + 1) j.val
    let v := yCoord r labels (i.val + 1) (j.val + 1)
    Rect.ordered (a.sub b) (u.sub v)
  | .inr (.inl i) =>
    let h := if i.val + 1 = r then Y.sub (yCoord r labels i.val 0)
      else (Rect.tile (label r labels i.val 0)).h
    Rect.ordered (xCoord r c labels X i.val 0) h
  | .inr (.inr j) =>
    Rect.ordered (Rect.tile (label r labels (r - 1) j.val)).w
      (Y.sub (yCoord r labels r j.val))

/-- The three classes of integer-enclosed holes, in interior, left, top order. -/
def holes (r c : ℕ) (labels : Array ℕ) (X Y : Side) : List Rect :=
  (gapIndices r c).map (gap r c labels X Y)

private def realGap {r c : ℕ} (g : HR.Grid.Layout r c) : GapIndex r c → HR.Box
  | .inl (i, j) => (g.interiorGap (i.val + 1) (j.val + 1)).dim.sorted
  | .inr (.inl i) => (g.leftGap i.val).dim.sorted
  | .inr (.inr j) => (g.topGap j.val).dim.sorted

/-- The exact normalized shapes corresponding to the evaluator's list. -/
def realHoles {r c : ℕ} (g : HR.Grid.Layout r c) : List HR.Box :=
  (gapIndices r c).map (realGap g)

private theorem coe_ofFn_equiv {n : ℕ} {α β : Type*} [Fintype α] (e : Fin n ≃ α) (f : α → β) :
    (List.ofFn (fun k => f (e k)) : Multiset β) = (univ : Finset α).val.map f := by
  rw [← Fin.univ_val_map, ← Function.comp_def, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem realHoles_eq {r c : ℕ} (g : HR.Grid.Layout r c) :
    (realHoles g : Multiset HR.Box) = g.holes.map HR.Box.sorted := by
  simp only [realHoles, gapIndices, List.map_append, List.map_ofFn, ← Multiset.coe_add,
    Function.comp_def]
  rw [coe_ofFn_equiv finProdFinEquiv.symm (fun t : Fin (r - 1) × Fin (c - 1) => realGap g (.inl t))]
  simp only [← Fin.univ_val_map, HR.Grid.Layout.holes, Multiset.map_add, Multiset.map_map]
  rfl

section Sound

variable {r c : ℕ} {labels : Array ℕ} {X Y : Side} {x y : ℝ}

private theorem label_pos (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) {i j : ℕ} (hi : i < r) (hj : j < c) :
    0 < label r labels i j := by
  have hidx : i + j * r < labels.toList.length := by
    have hu := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul, Nat.mul_comm c r] at hu
    simp only [Array.length_toList, hlen]
    omega
  rw [label_eq_list, HR.Grid.labelAt, List.getElem?_eq_getElem hidx]
  exact hpos _ (List.get_mem _ ⟨_, hidx⟩)

private theorem cell_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) {i j : ℕ} (hi : i < r) (hj : j < c) :
    (Rect.tile (label r labels i j)).Holds (HR.tile (HR.Grid.labelAt labels.toList r i j)) := by
  rw [← label_eq_list]
  exact Rect.tile_holds (label_pos hlen hpos hi hj)

private theorem widthSum_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) {i j : ℕ} (hi : i < r) :
    (widthSum r c labels i j).Holds
      (∑ k ∈ Ico j c, (HR.tile (HR.Grid.labelAt labels.toList r i k)).w) := by
  by_cases hj : j ≤ c
  · have h := sumSides_holds (n := c - j)
      (u := fun k => (HR.tile (HR.Grid.labelAt labels.toList r i (j + k))).w)
      (fun k hk => (cell_holds hlen hpos hi (show j + k < c by omega)).1)
    have hc : j + (c - j) = c := by omega
    rw [sum_shift (fun k => (HR.tile (HR.Grid.labelAt labels.toList r i k)).w) j (c - j), hc] at h
    exact h
  · have hz : c - j = 0 := by omega
    simpa only [widthSum, hz, sumSides, Ico_eq_empty_of_le (Nat.le_of_not_ge hj), sum_empty]
      using Side.exact_zero_holds

theorem yCoord_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) {i j : ℕ} (hi : i ≤ r) (hj : j < c) :
    (yCoord r labels i j).Holds ((HR.Grid.Layout.ofLabels r c labels.toList x y).yCoord i j) :=
  sumSides_holds fun _ hk => (cell_holds hlen hpos (hk.trans_le hi) hj).2

theorem xCoord_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) (hX : X.Holds x)
    (v : HR.Grid.Valid (HR.Grid.Layout.ofLabels r c labels.toList x y))
    {i j : ℕ} (hi : i < r) :
    (xCoord r c labels X i j).Holds ((HR.Grid.Layout.ofLabels r c labels.toList x y).xCoord i j) := by
  let g := HR.Grid.Layout.ofLabels r c labels.toList x y
  have hzero : 0 ≤ g.xCoord 0 0 := by
    apply sub_nonneg.mpr
    simpa [HR.Grid.Layout.xCoord, Nat.Ico_zero_eq_range] using v.width_fits
  have htarget : 0 ≤ g.xCoord i j :=
    hzero.trans ((g.xCoord_mono_row v (Nat.zero_le i) hi).trans
      (g.xCoord_mono_col v hi (Nat.zero_le j)))
  exact Side.sub_holds hX (widthSum_holds hlen hpos hi) (sub_nonneg.mp htarget)

private theorem yCoord_le (v : HR.Grid.Valid (HR.Grid.Layout.ofLabels r c labels.toList x y))
    {i j : ℕ} (hi : i ≤ r) (hj : j < c) :
    (HR.Grid.Layout.ofLabels r c labels.toList x y).yCoord i j ≤ y := by
  let g := HR.Grid.Layout.ofLabels r c labels.toList x y
  exact ((g.yCoord_mono_row v hi le_rfl hj).trans
    (g.yCoord_antitone_col v le_rfl (Nat.zero_le j) hj)).trans v.height_fits

private theorem gap_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) (hX : X.Holds x) (hY : Y.Holds y)
    (v : HR.Grid.Valid (HR.Grid.Layout.ofLabels r c labels.toList x y))
    (a : GapIndex r c) :
    (gap r c labels X Y a).Holds (realGap (HR.Grid.Layout.ofLabels r c labels.toList x y) a) := by
  let g := HR.Grid.Layout.ofLabels r c labels.toList x y
  rcases a with ⟨i, j⟩ | i | j
  · have hi := i.isLt
    have hj := j.isLt
    have hir : i.val + 1 < r := by omega
    have hjc : j.val + 1 < c := by omega
    have hw := Side.sub_holds
      (xCoord_holds hlen hpos hX v (j := j.val + 1) hir)
      (xCoord_holds hlen hpos hX v (j := j.val + 1) (show i.val < r by omega))
      (g.xCoord_mono_row v (Nat.le_succ i.val) hir)
    have hh := Side.sub_holds
      (yCoord_holds (x := x) (y := y) hlen hpos (i := i.val + 1) hir.le (show j.val < c by omega))
      (yCoord_holds hlen hpos hir.le hjc)
      (g.yCoord_antitone_col v hir.le (Nat.le_succ j.val) hjc)
    exact Rect.ordered_holds hw hh
  · have hi := i.isLt
    have hwidth := xCoord_holds hlen hpos hX v (j := 0) hi
    change (Rect.ordered (xCoord r c labels X i.val 0)
      (if i.val + 1 = r then Y.sub (yCoord r labels i.val 0)
        else (Rect.tile (label r labels i.val 0)).h)).Holds
      (HR.Box.sorted ⟨g.xCoord i.val 0 - 0,
        (if i.val + 1 = r then y else g.yCoord (i.val + 1) 0) - g.yCoord i.val 0⟩)
    rw [sub_zero]
    by_cases hilast : i.val + 1 = r
    · simp only [hilast, ite_true]
      exact Rect.ordered_holds hwidth
        (Side.sub_holds hY (yCoord_holds hlen hpos hi.le v.cols_pos) (yCoord_le v hi.le v.cols_pos))
    · simp only [hilast, ite_false, HR.Grid.Layout.yCoord_step]
      exact Rect.ordered_holds hwidth (cell_holds hlen hpos hi v.cols_pos).2
  · have hlast : r - 1 < r := by
      have hr := v.rows_pos
      omega
    change (Rect.ordered (Rect.tile (label r labels (r - 1) j.val)).w
      (Y.sub (yCoord r labels r j.val))).Holds
      (HR.Box.sorted ⟨g.xCoord (r - 1) (j.val + 1) - g.xCoord (r - 1) j.val,
        y - g.yCoord r j.val⟩)
    rw [g.xCoord_step _ _ j.isLt]
    exact Rect.ordered_holds (cell_holds hlen hpos hlast j.isLt).1
      (Side.sub_holds hY (yCoord_holds hlen hpos le_rfl j.isLt) (yCoord_le v le_rfl j.isLt))

theorem holes_holds (hlen : labels.size = r * c)
    (hpos : ∀ n ∈ labels.toList, 0 < n) (hX : X.Holds x) (hY : Y.Holds y)
    (v : HR.Grid.Valid (HR.Grid.Layout.ofLabels r c labels.toList x y)) :
    List.Forall₂ Rect.Holds (holes r c labels X Y)
      (realHoles (HR.Grid.Layout.ofLabels r c labels.toList x y)) := by
  unfold holes realHoles
  induction gapIndices r c with
  | nil => exact .nil
  | cons a as ih => exact .cons (gap_holds hlen hpos hX hY v a) ih

/-- A successful integer check certifies every output interval and the resulting packing move. -/
theorem sound (h : check r c labels X Y = true) (hX : X.Holds x) (hY : Y.Holds y) :
    let g := HR.Grid.Layout.ofLabels r c labels.toList x y
    let placed := (labels.toList : Multiset ℕ).map HR.tile + (realHoles g : Multiset HR.Box)
    HR.Grid.Valid g ∧ List.Forall₂ Rect.Holds (holes r c labels X Y) (realHoles g) ∧
      HR.Move {⟨x, y⟩} placed ∧ HR.area placed = x * y := by
  have hcheck : Check r c labels X Y := of_decide_eq_true h
  rcases hcheck with ⟨hr, hc, hlen, hpos, horder, hw, hh⟩
  have hpos' : ∀ n ∈ labels.toList, 0 < n := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hpos
  have hmono : StrictMono labels.toList.get := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp horder)) i.val j.val
      i.isLt j.isLt hij
  have hwidth := widthSum_holds hlen hpos' (j := 0) hr
  rw [Nat.Ico_zero_eq_range] at hwidth
  have hheight := yCoord_holds (x := x) (y := y) hlen hpos' le_rfl hc
  have hfitX := Side.le_of_holds hwidth hX hw
  have hfitY := Side.le_of_holds hheight hY hh
  obtain ⟨v, hmove, harea⟩ := HR.Grid.Layout.ofLabels_partition labels.toList x y hr hc
    (by simpa only [Array.length_toList] using hlen) hpos' hmono hfitX hfitY
  let g := HR.Grid.Layout.ofLabels r c labels.toList x y
  refine ⟨v, holes_holds hlen hpos' hX hY v, ?_, ?_⟩
  · have hsort : HR.Move g.holes (g.holes.map HR.Box.sorted) := by
      simpa using HR.Move.eachMap g.holes id HR.Box.sorted (fun b _ => HR.Move.sort b)
    rw [realHoles_eq]
    exact hmove.trans (hsort.extraLeft ((labels.toList : Multiset ℕ).map HR.tile))
  · have hsort : HR.area (g.holes.map HR.Box.sorted) = HR.area g.holes := by
      simp [HR.area, Multiset.map_map]
    rw [realHoles_eq, HR.area_add, hsort, ← HR.area_add]
    exact harea

end Sound
end HR.GridFixed

import HR.Cuts
import HR.Grid
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Multiset.Replicate

open scoped BigOperators
open Finset

noncomputable section

namespace HR.Grid

namespace Box

/-- The shape used by the packing interface for a rectangle with endpoints. -/
def dim (a : HR.Grid.Box) : HR.Box := ⟨a.width, a.height⟩

private def block (a : Box) : HR.Block := ⟨a.dim, a.left, a.bottom, false⟩

private theorem block_right (a : Box) : a.block.x + a.block.width = a.right := by
  change a.left + (a.right - a.left) = a.right
  ring

private theorem block_top (a : Box) : a.block.y + a.block.height = a.top := by
  change a.bottom + (a.top - a.bottom) = a.top
  ring

private theorem block_inside {a : Box} {X Y : ℝ} (h : a.Inside X Y) :
    a.block.inside ⟨X, Y⟩ := by
  rcases h with ⟨hl, _, hr, hb, _, ht⟩
  unfold HR.Block.inside
  rw [block_right, block_top]
  exact ⟨hl, hb, hr, ht⟩

private theorem block_sep {a b : Box} (h : a.Separated b) : a.block.sep b.block := by
  unfold HR.Block.sep
  rw [block_right, block_right, block_top, block_top]
  exact h

end Box

private theorem map_sum_univ {α β γ : Type*} [Fintype α] [Fintype β] (f : α ⊕ β → γ) :
    (univ : Finset (α ⊕ β)).val.map f =
      (univ : Finset α).val.map (fun a => f (.inl a)) +
        (univ : Finset β).val.map (fun b => f (.inr b)) := by
  rw [← univ_disjSum_univ, val_disjSum]
  simp only [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Function.comp_def]

namespace Layout

variable {r c : ℕ} (g : Layout r c)

/-- All three kinds of gap shapes, with one occurrence for each grid index. -/
def holes : Multiset HR.Box :=
  (univ : Finset (Fin (r - 1) × Fin (c - 1))).val.map
      (fun t => (g.interiorGap (t.1.val + 1) (t.2.val + 1)).dim) +
    ((univ : Finset (Fin r)).val.map (fun i => (g.leftGap i.val).dim) +
      (univ : Finset (Fin c)).val.map (fun j => (g.topGap j.val).dim))

private theorem item_dims :
    (univ : Finset (Item r c)).val.map (fun a => (g.item a).dim) =
      (univ : Finset (Fin r × Fin c)).val.map (fun t => (g.tile t.1.val t.2.val).dim) +
        g.holes := by
  simp only [Item, map_sum_univ]
  rfl

/-- The geometric grid supplies a packing move in any packing context. -/
theorem move (v : Valid g) : HR.Move {⟨g.X, g.Y⟩}
    ((univ : Finset (Fin r × Fin c)).val.map (fun t => (g.tile t.1.val t.2.val).dim) +
      g.holes) := by
  apply HR.Packed.move
  rw [← g.item_dims]
  refine ⟨(univ : Finset (Item r c)).val.map (fun a => (g.item a).block), ?_, ?_, ?_⟩
  · rw [Multiset.map_map]
    rfl
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    exact Box.block_inside (g.item_inside v a)
  · apply HR.pairs_map
    let : Std.Symm (fun a b : Item r c => a ≠ b) := ⟨fun _ _ => Ne.symm⟩
    let : Std.Symm (fun a b : Item r c => (g.item a).block.sep (g.item b).block) :=
      ⟨fun _ _ => HR.Block.sep_symm⟩
    exact HR.pairs_imp (Multiset.nodup_iff_pairwise.mp (univ : Finset (Item r c)).nodup)
      (fun _ _ _ _ h => Box.block_sep (g.item_separated v h))

/-- The shapes in the move retain exactly the enclosing rectangle's area. -/
theorem area_tiles_holes (v : Valid g) :
    HR.area ((univ : Finset (Fin r × Fin c)).val.map (fun t => (g.tile t.1.val t.2.val).dim) +
      g.holes) = g.X * g.Y := by
  rw [← g.item_dims, HR.area, Multiset.map_map]
  exact g.sum_item_area v

end Layout

/-- The label at row i and column j in column-major order. -/
def labelAt (labels : List ℕ) (r i j : ℕ) : ℕ :=
  (labels[i + j * r]?).getD 0

private theorem labelAt_eq_get (labels : List ℕ) {r i j : ℕ}
    (h : i + j * r < labels.length) :
    labelAt labels r i j = labels.get ⟨i + j * r, h⟩ := by
  rw [labelAt, List.getElem?_eq_getElem h]
  rfl

private theorem cell_index_lt {r c i j : ℕ} (hi : i < r) (hj : j < c) :
    i + j * r < r * c := by
  calc
    i + j * r < r + j * r := Nat.add_lt_add_right hi _
    _ = (j + 1) * r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ c * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)
    _ = r * c := Nat.mul_comm c r

private def columnMajorEquiv {r c : ℕ} {labels : List ℕ} (hlen : labels.length = r * c) :
    (Fin r × Fin c) ≃ Fin labels.length :=
  (Equiv.prodComm (Fin r) (Fin c)).trans
    (finProdFinEquiv.trans (finCongr ((Nat.mul_comm c r).trans hlen.symm)))

private theorem columnMajorEquiv_val {r c : ℕ} {labels : List ℕ}
    (hlen : labels.length = r * c) (p : Fin r × Fin c) :
    (columnMajorEquiv hlen p).val = p.1.val + p.2.val * r := by
  change p.1.val + r * p.2.val = _
  rw [Nat.mul_comm r p.2.val]

namespace Layout

/-- Instantiate the grid with the original harmonic tile shapes. -/
def ofLabels (r c : ℕ) (labels : List ℕ) (X Y : ℝ) : Layout r c :=
  ⟨fun i j => (HR.tile (labelAt labels r i j)).w,
    fun i j => (HR.tile (labelAt labels r i j)).h, X, Y⟩

/-- Positive labels in strictly increasing index order satisfy the grid hypotheses. -/
theorem ofLabels_valid {r c : ℕ} (labels : List ℕ) (X Y : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hlen : labels.length = r * c)
    (hpos : ∀ n ∈ labels, 0 < n) (hmono : StrictMono labels.get)
    (hX : (∑ j ∈ range c, (HR.tile (labelAt labels r 0 j)).w) ≤ X)
    (hY : (∑ i ∈ range r, (HR.tile (labelAt labels r i 0)).h) ≤ Y) :
    Valid (ofLabels r c labels X Y) := by
  have hindex {i j : ℕ} (hi : i < r) (hj : j < c) : i + j * r < labels.length := by
    rw [hlen]
    exact cell_index_lt hi hj
  have hpositive {i j : ℕ} (hi : i < r) (hj : j < c) : 0 < labelAt labels r i j := by
    rw [labelAt_eq_get labels (hindex hi hj)]
    exact hpos _ (List.get_mem labels _)
  have hle {i j k l : ℕ} (hi : i < r) (hj : j < c) (hk : k < r) (hl : l < c)
      (h : i + j * r ≤ k + l * r) : labelAt labels r i j ≤ labelAt labels r k l := by
    rw [labelAt_eq_get labels (hindex hi hj), labelAt_eq_get labels (hindex hk hl)]
    exact hmono.monotone h
  refine ⟨hr, hc, ?_, ?_, ?_, ?_, hX, hY⟩
  · intro i j hi hj
    exact one_div_pos.mpr (Nat.cast_pos.mpr (hpositive hi hj))
  · intro i j _ _
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  · intro i k j hik hk hj
    have hi := hik.trans_lt hk
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpositive hi hj))
      (Nat.cast_le.mpr (hle hi hj hk hj (Nat.add_le_add_right hik _)))
  · intro i j l hi hjl hl
    have hj := hjl.trans_lt hl
    exact one_div_le_one_div_of_le
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      (add_le_add (Nat.cast_le.mpr
        (hle hi hj hi hl (Nat.add_le_add_left (Nat.mul_le_mul_right r hjl) i))) le_rfl)

theorem tile_dim_ofLabels {r c : ℕ} (labels : List ℕ) (X Y : ℝ) (i : Fin r) (j : Fin c) :
    ((ofLabels r c labels X Y).tile i.val j.val).dim = HR.tile (labelAt labels r i.val j.val) := by
  change HR.Box.mk ((ofLabels r c labels X Y).tile i.val j.val).width
    ((ofLabels r c labels X Y).tile i.val j.val).height = _
  rw [tile_width _ _ _ j.isLt, tile_height]
  rfl

/-- The indexed tile shapes enumerate the original list, including multiplicities. -/
theorem tiles_ofLabels {r c : ℕ} (labels : List ℕ) (X Y : ℝ)
    (hlen : labels.length = r * c) :
    (univ : Finset (Fin r × Fin c)).val.map
      (fun t => ((ofLabels r c labels X Y).tile t.1.val t.2.val).dim) =
        (labels : Multiset ℕ).map HR.tile := by
  let e := columnMajorEquiv hlen
  have hlabel (p : Fin r × Fin c) : labelAt labels r p.1.val p.2.val = labels.get (e p) := by
    have he : (e p).val = p.1.val + p.2.val * r := columnMajorEquiv_val hlen p
    have hi := (e p).isLt
    rw [he] at hi
    rw [labelAt_eq_get labels hi]
    exact congrArg labels.get (Fin.ext he.symm)
  calc
    _ = (univ : Finset (Fin r × Fin c)).val.map
          (fun t => HR.tile (labels.get (e t))) := by
      apply congrArg (fun f => (univ : Finset (Fin r × Fin c)).val.map f)
      funext p
      rw [tile_dim_ofLabels, hlabel]
    _ = (((univ : Finset (Fin r × Fin c)).val.map e).map labels.get).map HR.tile := by
      simp only [Multiset.map_map, Function.comp_def]
    _ = _ := by rw [Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]

/-- The label-list instance of the grid gives validity, the packing move, and area. -/
theorem ofLabels_partition {r c : ℕ} (labels : List ℕ) (X Y : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hlen : labels.length = r * c)
    (hpos : ∀ n ∈ labels, 0 < n) (hmono : StrictMono labels.get)
    (hX : (∑ j ∈ range c, (HR.tile (labelAt labels r 0 j)).w) ≤ X)
    (hY : (∑ i ∈ range r, (HR.tile (labelAt labels r i 0)).h) ≤ Y) :
    let g := ofLabels r c labels X Y
    Valid g ∧ HR.Move {⟨X, Y⟩} ((labels : Multiset ℕ).map HR.tile + g.holes) ∧
      HR.area ((labels : Multiset ℕ).map HR.tile + g.holes) = X * Y := by
  dsimp only
  have v := ofLabels_valid labels X Y hr hc hlen hpos hmono hX hY
  have hm := (ofLabels r c labels X Y).move v
  have ha := (ofLabels r c labels X Y).area_tiles_holes v
  rw [tiles_ofLabels labels X Y hlen] at hm ha
  exact ⟨v, hm, ha⟩

end Layout
end HR.Grid


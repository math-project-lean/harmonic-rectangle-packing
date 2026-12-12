import HR.Fixed
import HR.Partition
import Mathlib.Order.Interval.Finset.Nat

/-! The seed trace uses exact integer lengths with a common denominator.
A tile node makes two cuts. Its remaining children are traversed recursively. -/

namespace HR.Start

open HR.Fixed

def ofFloors (f : ℕ × ℕ) : Rect :=
  ⟨Side.enclosed f.1, Side.enclosed f.2⟩

structure Size where
  w : ℕ
  h : ℕ

namespace Size

def tile (d n : ℕ) (rot : Bool) : Size :=
  if rot then ⟨d / (n + 1), d / n⟩ else ⟨d / n, d / (n + 1)⟩

def first (s t : Size) (vertical : Bool) : Size :=
  ⟨s.w - t.w, if vertical then s.h else t.h⟩

def second (s t : Size) (vertical : Bool) : Size :=
  ⟨if vertical then t.w else s.w, s.h - t.h⟩

def floors (s : Size) (d : ℕ) : ℕ × ℕ :=
  (min s.w s.h * Q / d, max s.w s.h * Q / d)

end Size

structure Gap where
  rank : ℕ
  size : Size

/-- Group by the indicated bits from most to least significant.
The proof uses only preservation of occurrences. The final check compares exact lists. -/
def radix (key : α → ℕ) : ℕ → List α → List α
  | 0, xs => xs
  | bits + 1, xs =>
    let halves := xs.partition fun x => !(key x).testBit bits
    radix key bits halves.1 ++ radix key bits halves.2

private theorem radix_perm (key : α → ℕ) (bits : ℕ) (xs : List α) :
    (radix key bits xs).Perm xs := by
  induction bits generalizing xs with
  | zero => exact .refl _
  | succ bits ih =>
    rw [radix, List.partition_eq_filter_filter]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

inductive Tree where
  | zero
  | gap (rank : ℕ)
  | tile (n : ℕ) (rot vertical : Bool) (a b : Tree)

namespace Tree

def valid (d : ℕ) : Tree → Size → Bool
  | .zero, s => (s.w == 0) || (s.h == 0)
  | .gap _, s => decide (0 < s.w) && decide (0 < s.h)
  | .tile n rot vertical a b, s =>
    let t := Size.tile d n rot
    (decide (0 < n) && (d % n == 0) && (d % (n + 1) == 0)) &&
      (decide (t.w ≤ s.w) && decide (t.h ≤ s.h)) &&
      (a.valid d (s.first t vertical) && b.valid d (s.second t vertical))

def tiles : Tree → List ℕ
  | .zero | .gap _ => []
  | .tile n _ _ a b => n :: (a.tiles ++ b.tiles)

def gaps (d : ℕ) : Tree → Size → List Gap
  | .zero, _ => []
  | .gap rank, s => [⟨rank, s⟩]
  | .tile n rot vertical a b, s =>
    let t := Size.tile d n rot
    a.gaps d (s.first t vertical) ++ b.gaps d (s.second t vertical)

def orderedGaps (d : ℕ) (trace : Tree) : List Gap :=
  radix Gap.rank 11 (trace.gaps d ⟨d, d⟩)

end Tree

noncomputable section

private def scale (d n : ℕ) : ℝ := (n : ℝ) / (d : ℝ)

private theorem scale_nonneg (d n : ℕ) : 0 ≤ scale d n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem scale_mono {d x y : ℕ} (h : x ≤ y) : scale d x ≤ scale d y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

private theorem scale_sub {d x y : ℕ} (h : y ≤ x) :
    scale d (x - y) = scale d x - scale d y := by
  rw [scale, scale, scale, Nat.cast_sub h, sub_div]

private theorem scale_div {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hm : d % n = 0) :
    scale d (d / n) = 1 / (n : ℝ) := by
  have h := Nat.mod_add_div d n
  rw [hm, zero_add, mul_comm] at h
  rw [scale, div_eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')
    (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  exact_mod_cast h

private theorem scale_holds {d n : ℕ} (hd : 0 < d) :
    (Side.enclosed (n * Q / d)).Holds (scale d n) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlo := Nat.div_mul_le_self (n * Q) d
  have hhi : n * Q ≤ (n * Q / d + 1) * d := by
    have hrem := Nat.mod_lt (n * Q) hd
    have heq := Nat.mod_add_div (n * Q) d
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * Q / d) d]
    omega
  change ((n * Q / d : ℕ) : ℝ) ≤ (Q : ℝ) * ((n : ℝ) / (d : ℝ)) ∧
    (Q : ℝ) * ((n : ℝ) / (d : ℝ)) ≤ ((n * Q / d + 1 : ℕ) : ℝ)
  rw [← mul_div_assoc, mul_comm (Q : ℝ) (n : ℝ)]
  constructor
  · apply (le_div_iff₀ hdR).mpr
    exact_mod_cast hlo
  · apply (div_le_iff₀ hdR).mpr
    exact_mod_cast hhi

namespace Size

def box (s : Size) (d : ℕ) : Box := ⟨scale d s.w, scale d s.h⟩

private theorem split (s t : Size) {d : ℕ} (hw : t.w ≤ s.w) (hh : t.h ≤ s.h)
    (vertical : Bool) :
    Part {s.box d} ({t.box d} + {(s.first t vertical).box d} +
      {(s.second t vertical).box d}) := by
  cases vertical
  · have h₁ := Part.splitH (s.box d) (scale_nonneg d t.h) (scale_mono hh)
    have h₂ := Part.splitW (⟨scale d s.w, scale d t.h⟩ : Box)
      (scale_nonneg d t.w) (scale_mono hw)
    simpa only [box, first, second, Bool.false_eq_true, ite_false, scale_sub hw, scale_sub hh]
      using h₁.trans (h₂.extra _)
  · have h₁ := Part.splitW (s.box d) (scale_nonneg d t.w) (scale_mono hw)
    have h₂ := Part.splitH (⟨scale d t.w, scale d s.h⟩ : Box)
      (scale_nonneg d t.h) (scale_mono hh)
    refine (h₁.trans (h₂.extra _)).trans (Part.congr ?_)
    simp only [box, first, second, ite_true, scale_sub hw, scale_sub hh]
    ac_rfl

private theorem place {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hm : d % n = 0)
    (hm' : d % (n + 1) = 0) (rot : Bool) :
    Part {(Size.tile d n rot).box d} {HR.tile n} := by
  have h := scale_div hd hn hm
  have h' := scale_div hd (Nat.succ_pos n) hm'
  cases rot
  · simp only [Size.tile, Bool.false_eq_true, ite_false, box, h, h', HR.tile, Nat.cast_succ]
    exact Part.refl _
  · simpa only [Size.tile, ite_true, box, h, h', Nat.cast_succ, HR.tile, Box.swap] using
      Part.swap (HR.tile n).swap

private theorem sorted_holds {d : ℕ} (hd : 0 < d) (s : Size) :
    (ofFloors (s.floors d)).Holds (s.box d).sorted := by
  rcases le_total s.w s.h with h | h
  · have hs := scale_mono (d := d) h
    simpa only [ofFloors, floors, box, Box.sorted, Rect.Holds,
      min_eq_left h, max_eq_right h, min_eq_left hs, max_eq_right hs] using
        And.intro (scale_holds (n := s.h) hd) (scale_holds (n := s.w) hd)
  · have hs := scale_mono (d := d) h
    simpa only [ofFloors, floors, box, Box.sorted, Rect.Holds,
      min_eq_right h, max_eq_left h, min_eq_right hs, max_eq_left hs] using
        And.intro (scale_holds (n := s.w) hd) (scale_holds (n := s.h) hd)

end Size

def Gap.box (d : ℕ) (g : Gap) : Box := (g.size.box d).sorted

private theorem holds_maps {d : ℕ} (hd : 0 < d) (gs : List Gap) :
    List.Forall₂ Rect.Holds (gs.map fun g => ofFloors (g.size.floors d)) (gs.map (Gap.box d)) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih => exact .cons (Size.sorted_holds hd g.size) ih

theorem Tree.replay {d : ℕ} (hd : 0 < d) (t : Tree) (s : Size)
    (ok : t.valid d s = true) :
    Part {s.box d} (((t.tiles : Multiset ℕ).map HR.tile) +
      ((t.gaps d s : Multiset Gap).map (Gap.box d))) := by
  induction t generalizing s with
  | zero =>
    simp only [Tree.valid, Bool.or_eq_true, beq_iff_eq] at ok
    simp only [tiles, gaps, Multiset.coe_nil, Multiset.map_zero, zero_add]
    rcases ok with h | h
    · apply Part.ignoreW
      simp [Size.box, scale, h]
    · apply Part.ignoreH
      simp [Size.box, scale, h]
  | gap rank =>
    simpa only [tiles, gaps, Multiset.coe_nil, Multiset.map_zero, zero_add,
      Multiset.coe_singleton, Multiset.map_singleton, Gap.box] using Part.sort (s.box d)
  | tile n rot vertical a b ih₁ ih₂ =>
    let u := Size.tile d n rot
    change (((decide (0 < n) && (d % n == 0) && (d % (n + 1) == 0)) &&
      (decide (u.w ≤ s.w) && decide (u.h ≤ s.h))) &&
      (a.valid d (s.first u vertical) && b.valid d (s.second u vertical))) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨hn, hm⟩, hm'⟩, hw, hh⟩, ha, hb⟩ := ok
    have hp := Size.place hd hn hm hm' rot
    refine ((s.split u hw hh vertical).trans ((hp.parallel (ih₁ _ ha)).parallel
      (ih₂ _ hb))).trans (Part.congr ?_)
    simp only [tiles, gaps, ← Multiset.cons_coe, ← Multiset.coe_add,
      Multiset.map_add, ← Multiset.singleton_add]
    ac_rfl

theorem finish {d : ℕ} (hd : 0 < d) (t : Tree) (pFloor : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) (ok : t.valid d ⟨d, d⟩ = true)
    (ht : radix id 11 t.tiles = List.range' 1 1999)
    (hg : (t.orderedGaps d).map (fun g => g.size.floors d) = pFloor :: rest) :
    ∃ (p : Box) (U : List Box),
      Part {sq} (((Finset.Ico 1 2000).val.map HR.tile) + {p} + (U : Multiset Box)) ∧
        (ofFloors pFloor).Holds p ∧ List.Forall₂ Rect.Holds (rest.map ofFloors) U := by
  have hstart : (⟨d, d⟩ : Size).box d = sq := by
    simp [Size.box, scale, sq, hd.ne']
  have htiles : (t.tiles : Multiset ℕ) = (Finset.Ico 1 2000).val := by
    rw [Nat.Ico_eq_range']
    apply Multiset.coe_eq_coe.mpr
    change t.tiles.Perm (List.range' 1 1999)
    rw [← ht]
    exact (radix_perm _ _ _).symm
  have hgaps : (t.gaps d ⟨d, d⟩ : Multiset Gap) = (t.orderedGaps d : Multiset Gap) :=
    Multiset.coe_eq_coe.mpr (radix_perm Gap.rank 11 _).symm
  have hp := t.replay hd ⟨d, d⟩ ok
  rw [hstart, htiles, hgaps] at hp
  cases eq : t.orderedGaps d with
  | nil => simp [eq] at hg
  | cons g gs =>
    rw [eq, List.map_cons] at hg
    obtain ⟨hhead, htail⟩ := List.cons.inj hg
    have hrest := holds_maps hd gs
    change List.Forall₂ Rect.Holds (gs.map (ofFloors ∘ (fun g => g.size.floors d))) _ at hrest
    rw [← List.map_map, htail] at hrest
    refine ⟨g.box d, gs.map (Gap.box d), ?_, ?_, hrest⟩
    · rw [eq, ← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add,
        Multiset.map_coe, ← add_assoc] at hp
      exact hp
    · rw [← hhead]
      exact Size.sorted_holds hd g.size

end

end HR.Start

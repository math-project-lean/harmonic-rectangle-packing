import HarmonicPacking
import HR.Shape
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Passage from a finite state carrying each sufficiently small label to the
literal infinite placement in HarmonicPacking. The index change is n = k+1.
No compatibility of the positions as the cutoff varies is needed.
-/
noncomputable section
namespace HR
open HarmonicPacking Set
private abbrev Point := ℝ × ℝ × Bool
private abbrev States := ℕ → Point

private def legal : Set States :=
  {p | ∀ i, p i ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ (univ : Set Bool)}

private theorem legal_compact : IsCompact legal := by
  apply isCompact_pi_infinite
  exact fun _ => isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)

private def view (p : States) (i : ℕ) : Placement := ⟨(p i).1, (p i).2.1, (p i).2.2⟩

private theorem closed_all {ι : Sort*} {f : ι → States → Prop}
    (h : ∀ i, IsClosed {s | f i s}) : IsClosed {s | ∀ i, f i s} := by
  simp only [ofPred_forall]
  exact isClosed_iInter h

private theorem cx (i : ℕ) : Continuous (fun p : States => (view p i).x) :=
  (continuous_apply i).fst
private theorem cy (i : ℕ) : Continuous (fun p : States => (view p i).y) :=
  (continuous_apply i).snd.fst
private theorem cw (i : ℕ) : Continuous (fun p : States => width i (view p i)) := by
  let f : Bool → ℝ := fun a => if a then shortSide i else longSide i
  exact (continuous_of_discreteTopology (f:=f)).comp (continuous_apply i).snd.snd
private theorem ch (i : ℕ) : Continuous (fun p : States => height i (view p i)) := by
  let f : Bool → ℝ := fun a => if a then longSide i else shortSide i
  exact (continuous_of_discreteTopology (f:=f)).comp (continuous_apply i).snd.snd

private theorem fits_closed (i : ℕ) :
    IsClosed {p : States | Fits 1 i (view p i)} :=
  (isClosed_le continuous_const (cx i)).inter
    ((isClosed_le continuous_const (cy i)).inter
      ((isClosed_le ((cx i).add (cw i)) continuous_const).inter
        (isClosed_le ((cy i).add (ch i)) continuous_const)))

private theorem sep_closed (i j : ℕ) :
    IsClosed {p : States | Separated i j (view p i) (view p j)} :=
  (isClosed_le ((cx i).add (cw i)) (cx j)).union
    ((isClosed_le ((cx j).add (cw j)) (cx i)).union
      ((isClosed_le ((cy i).add (ch i)) (cy j)).union
        (isClosed_le ((cy j).add (ch j)) (cy i))))

private def finiteSet (N : ℕ) : Set States := legal ∩ {p | IsPrefixPacking 1 N (view p)}
private theorem finiteSet_closed (n : ℕ) : IsClosed (finiteSet n) := by
  apply legal_compact.isClosed.inter
  unfold IsPrefixPacking
  rw [ofPred_and]
  apply IsClosed.inter
  · apply closed_all; intro i
    apply closed_all; intro _
    exact fits_closed i
  · apply closed_all; intro i
    apply closed_all; intro j
    apply closed_all; intro _
    apply closed_all; intro _
    exact sep_closed i j

private theorem finiteSet_nonempty {n : ℕ} (h : PrefixPackable 1 n) : (finiteSet n).Nonempty := by
  obtain ⟨p,hp⟩ := h
  let r : States := fun i => if i<n then ((p i).x,(p i).y,(p i).rotated) else (0,0,false)
  have eq (i : ℕ) (hi : i<n) : view r i = p i := by simp [view,r,hi]
  refine ⟨r, ?_, ?_⟩
  · intro i
    by_cases hi : i < n
    · obtain ⟨a,b,c,d⟩ := hp.1 i hi
      have hu : 0 < width i (p i) := by
        unfold width
        split <;> first | exact longSide_pos _ | exact shortSide_pos _
      have hv : 0 < height i (p i) := by
        unfold height
        split <;> first | exact longSide_pos _ | exact shortSide_pos _
      rw [show r i = ((p i).x,(p i).y,(p i).rotated) from ite_eq_left hi]
      exact ⟨⟨a,(le_add_of_nonneg_right hu.le).trans c⟩,⟨b,(le_add_of_nonneg_right hv.le).trans d⟩,mem_univ _⟩
    · simp [r,hi]
  · change IsPrefixPacking 1 n (view r)
    refine ⟨fun i hi => ?_,fun i j hij hj => ?_⟩
    · rw [eq i hi]; exact hp.1 i hi
    · rw [eq i (hij.trans hj),eq j hj]; exact hp.2 _ _ hij hj

theorem all_prefix_iff : UnitSquareQuestion ↔ ∀ n, PrefixPackable 1 n := by
  refine ⟨fun h n => packable_implies_prefix 1 h n, ?_⟩
  intro h
  have anti (i : ℕ) : finiteSet (i+1) ⊆ finiteSet i := by
    rintro p ⟨hp,ha,hb⟩
    exact ⟨hp,fun k hk => ha _ (Nat.lt_succ_of_lt hk),
      fun k l hkl hl => hb _ _ hkl (Nat.lt_succ_of_lt hl)⟩
  have compact : IsCompact (finiteSet 0) :=
    legal_compact.of_isClosed_subset (finiteSet_closed 0) inter_subset_left
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    finiteSet anti (fun i => finiteSet_nonempty (h i)) compact finiteSet_closed
  refine ⟨view p,fun k => ?_,fun k l hkl => ?_⟩
  · exact (mem_iInter.mp hp (k+1)).2.1 k (Nat.lt_succ_self k)
  · exact (mem_iInter.mp hp (l+1)).2.2 k l hkl (Nat.lt_succ_self l)

theorem sep_of_mem {s : Multiset Block} {p q : Block}
    (hs : s.Pairwise Block.sep) (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q) :
    p.sep q := by
  have h : s.toList.Pairwise Block.sep :=
    Multiset.pairwise_coe_iff_pairwise.mp (by simpa)
  obtain ⟨i,hi⟩ := List.get_of_mem (Multiset.mem_toList.mpr hp)
  obtain ⟨j,hj⟩ := List.get_of_mem (Multiset.mem_toList.mpr hq)
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [← hi, ← hj]; exact h.rel_get_of_lt lt
  · subst j; exact (hne (hi.symm.trans hj)).elim
  · rw [← hi, ← hj]; exact Block.sep_symm (h.rel_get_of_lt gt)

def Block.toPlacement (p : Block) : Placement := ⟨p.x,p.y,p.rot⟩

theorem Block.sizes {p : Block} {k : ℕ} (h : p.box = tile (k+1)) :
    p.width = HarmonicPacking.width k p.toPlacement ∧ p.height = HarmonicPacking.height k p.toPlacement := by
  norm_num [Block.width, Block.height, HarmonicPacking.width, HarmonicPacking.height,
    toPlacement, h, tile, shortSide, longSide, add_assoc]

theorem prefix_from_packed {S : Multiset Box} (h : Packed sq S)
    {n : ℕ} (hall : ∀ k < n, tile (k+1) ∈ S) : PrefixPackable 1 n := by
  obtain ⟨l,rfl,hi,hs⟩ := h
  have ha (k : ℕ) : ∃ p : Block, k < n → p ∈ l ∧ p.box = tile (k+1) := by
    by_cases hk : k < n
    · obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp (hall k hk)
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨⟨sq,0,0,false⟩,fun hn => (hk hn).elim⟩
  choose f hf using ha
  refine ⟨fun k => (f k).toPlacement,?_,?_⟩
  · intro k hk
    have h := hi _ (hf k hk).1
    obtain ⟨hw,hh⟩ := Block.sizes (hf k hk).2
    exact ⟨h.1,h.2.1,by rw [← hw]; exact h.2.2.1,by rw [← hh]; exact h.2.2.2⟩
  · intro i j hij hj
    have pi := hf i (hij.trans hj)
    have pj := hf j hj
    have hn : f i ≠ f j := by
      intro e
      have he := congrArg Box.w (pi.2.symm.trans ((congrArg Block.box e).trans pj.2))
      simp [tile] at he
      omega
    have d := sep_of_mem hs pi.1 pj.1 hn
    unfold Separated
    rw [← (Block.sizes pi.2).1,← (Block.sizes pj.2).1,← (Block.sizes pi.2).2,← (Block.sizes pj.2).2]
    exact d

theorem of_arbitrary_packed
    (h : ∀ n : ℕ, ∃ S : Multiset Box, Packed sq S ∧ ∀ k < n, tile (k+1) ∈ S) :
    UnitSquareQuestion := by
  apply all_prefix_iff.mpr
  intro n
  obtain ⟨_,hp,ha⟩ := h n
  exact prefix_from_packed hp ha

end HR


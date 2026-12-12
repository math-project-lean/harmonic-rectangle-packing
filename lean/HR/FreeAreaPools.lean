import HR.Offers
import HR.SpectrumSlots
import HR.FreeAreaPhase
import Mathlib.Data.Finset.Union

namespace HR

open Finset

/-- Tail labels whose tile bin belongs to the given phase. -/
def tilePhase (i : ℕ) : Finset ℕ :=
  (Ico (max J (q i)) (q (i + 1))).biUnion labels

private theorem pool_tile_height_pos (n : ℕ) : 0 < (tile n).h := by
  unfold tile
  positivity

private theorem pool_tile_height_le_T {n : ℕ} (hn : M ≤ n) : (tile n).h ≤ T := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast M_pos
  have hnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  change (1 : ℝ) / ((n : ℝ) + 1) ≤ T
  rw [show T = 1 / (M : ℝ) by rw [castM]; rfl]
  exact div_le_div_of_nonneg_left (by norm_num) hM (by linarith only [hnR])

private theorem pool_tail_bin {n : ℕ} (hn : M ≤ n) : J ≤ tbin n :=
  le_bin (pool_tile_height_pos n) (by simpa only [b_J] using pool_tile_height_le_T hn)

private theorem pool_label_bin {k n : ℕ} (hk : J ≤ k) (hn : n ∈ labels k) :
    tbin n = k :=
  ((mem_labels_iff hk).mp hn).2.index

theorem mem_tilePhase_iff {n i : ℕ} :
    n ∈ tilePhase i ↔ M ≤ n ∧ phaseRank (tbin n) = i := by
  simp only [tilePhase, mem_biUnion, mem_Ico]
  constructor
  · rintro ⟨k, ⟨hlo, hhi⟩, hn⟩
    have hk := (le_max_left J (q i)).trans hlo
    have hqi := (le_max_right J (q i)).trans hlo
    refine ⟨((mem_labels_iff hk).mp hn).1, ?_⟩
    rw [pool_label_bin hk hn]
    exact (phaseRank_eq_iff ((q_ge_J₀ i).trans hqi)).mpr (phase_mem_iff.mpr ⟨hqi, hhi⟩)
  · rintro ⟨hn, hi⟩
    have hk := pool_tail_bin hn
    have hk₀ := (show J₀ ≤ J by decide).trans hk
    obtain ⟨hlo, hhi⟩ := phase_mem_iff.mp ((phaseRank_eq_iff hk₀).mp hi)
    exact ⟨tbin n, ⟨max_le hk hlo, hhi⟩,
      (mem_labels_iff hk).mpr ⟨hn, bin_spec (pool_tile_height_pos n) (pool_tile_height_le_T hn)⟩⟩

theorem tilePhase_width {n i : ℕ} (hn : n ∈ tilePhase i) :
    (tile n).w ≤ 1.002 * qTop i := by
  have hM := (mem_tilePhase_iff.mp hn).1
  have hnR : (500 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 500 ≤ n from (by decide : 500 ≤ M).trans hM)
  have hnPos : 0 < (n : ℝ) := by linarith only [hnR]
  have hw : (tile n).w ≤ 1.002 * (tile n).h := by
    change (1 : ℝ) / (n : ℝ) ≤ 1.002 * (1 / ((n : ℝ) + 1))
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ hnPos (by positivity)).mpr (by linarith only [hnR])
  obtain ⟨k, hk, hnk⟩ := mem_biUnion.mp hn
  have hlo := (mem_Ico.mp hk).1
  have hJ := (le_max_left J (q i)).trans hlo
  have hq := (le_max_right J (q i)).trans hlo
  have ht : (tile n).h ≤ qTop i :=
    (((mem_labels_iff hJ).mp hnk).2.2).trans
      (b_anti (J₀_pos.trans_le (q_ge_J₀ i)) hq)
  exact hw.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem tilePhase_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (tilePhase i) (tilePhase j) := by
  refine disjoint_left.mpr ?_
  intro n hn hm
  exact h ((mem_tilePhase_iff.mp hn).2.symm.trans (mem_tilePhase_iff.mp hm).2)

-- The final group retains the whole remainder once it is smaller than 2048.
private def poolInterval (a len : ℕ) : Finset Pool :=
  if 2048 ≤ len then
    insert (Ico a (a + 1024)) (poolInterval (a + 1024) (len - 1024))
  else {Ico a (a + len)}
termination_by len
decreasing_by omega

private theorem poolInterval_spec (a len : ℕ) (hlen : 1024 ≤ len) :
    (poolInterval a len).biUnion id = Ico a (a + len) ∧
      (poolInterval a len : Set Pool).PairwiseDisjoint id ∧
      (∀ g ∈ poolInterval a len, 1024 ≤ g.card ∧ g.card ≤ 2047) := by
  induction len using Nat.strong_induction_on generalizing a with
  | _ len ih =>
    rw [poolInterval]
    split
    · rename_i hsplit
      obtain ⟨hcover, hdisjoint, hsize⟩ :=
        ih (len - 1024) (by omega) (a + 1024) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [biUnion_insert, hcover]
        ext n
        simp only [id_eq, mem_union, mem_Ico]
        omega
      · rw [coe_insert]
        refine hdisjoint.insert (fun g hg _ => disjoint_left.mpr ?_)
        intro n hn hng
        have htail : n ∈ (poolInterval (a + 1024) (len - 1024)).biUnion id :=
          mem_biUnion.mpr ⟨g, hg, hng⟩
        rw [hcover] at htail
        exact (mem_Ico.mp hn).2.not_ge (mem_Ico.mp htail).1
      · intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · rw [Nat.card_Ico]
          omega
        · exact hsize g hg
    · rename_i hlast
      refine ⟨by rw [singleton_biUnion]; rfl, by simp, ?_⟩
      intro g hg
      rw [mem_singleton.mp hg, Nat.card_Ico]
      omega

private def labelPools (k : ℕ) : Finset Pool :=
  poolInterval (first k) (first (k + 1) - first k)

private theorem labelPools_spec {k : ℕ} (hk : J ≤ k) :
    (labelPools k).biUnion id = labels k ∧
      (labelPools k : Set Pool).PairwiseDisjoint id ∧
      (∀ g ∈ labelPools k, 1024 ≤ g.card ∧ g.card ≤ 2047) := by
  have hc := labels_card_lower hk
  rw [labels, Nat.card_Ico] at hc
  have hf := first_mono (Nat.le_succ k)
  have he : first k + (first (k + 1) - first k) = first (k + 1) := by omega
  simpa only [labelPools, labels, he] using
    poolInterval_spec (first k) (first (k + 1) - first k) (by omega)

private theorem labelPool_subset {k : ℕ} {g : Pool} (hk : J ≤ k)
    (hg : g ∈ labelPools k) : g ⊆ labels k := by
  have hsub := subset_biUnion_of_mem id hg
  rwa [(labelPools_spec hk).1] at hsub

/-- The groups of a tile phase, obtained by splitting each bin separately. -/
def pools (i : ℕ) : Finset Pool :=
  (Ico (max J (q i)) (q (i + 1))).biUnion labelPools

private theorem pool_bin_witness {g : Pool} {i : ℕ} (hg : g ∈ pools i) :
    ∃ k, J ≤ k ∧ k ∈ phase i ∧ g ∈ labelPools k := by
  obtain ⟨k, hk, hgk⟩ := mem_biUnion.mp hg
  have ⟨hlo, hhi⟩ := mem_Ico.mp hk
  exact ⟨k, (le_max_left _ _).trans hlo,
    phase_mem_iff.mpr ⟨(le_max_right _ _).trans hlo, hhi⟩, hgk⟩

theorem pools_cover (i : ℕ) : (pools i).biUnion id = tilePhase i := by
  rw [pools, biUnion_biUnion, tilePhase]
  refine biUnion_congr rfl fun k hk => ?_
  exact (labelPools_spec ((le_max_left _ _).trans (mem_Ico.mp hk).1)).1

theorem pools_disjoint (i : ℕ) : (pools i : Set Pool).PairwiseDisjoint id := by
  intro g hg g' hg' hne
  obtain ⟨k, hk, _, hgk⟩ := pool_bin_witness hg
  obtain ⟨k', hk', _, hgk'⟩ := pool_bin_witness hg'
  by_cases he : k = k'
  · subst k'
    exact (labelPools_spec hk).2.1 hgk hgk' hne
  · refine disjoint_left.mpr ?_
    intro n hn hn'
    exact he ((pool_label_bin hk (labelPool_subset hk hgk hn)).symm.trans
      (pool_label_bin hk' (labelPool_subset hk' hgk' hn')))

theorem pools_size {g : Pool} {i : ℕ} (hg : g ∈ pools i) :
    1024 ≤ g.card ∧ g.card ≤ 2047 := by
  obtain ⟨k, hk, _, hgk⟩ := pool_bin_witness hg
  exact (labelPools_spec hk).2.2 g hgk

theorem pools_bin {g : Pool} {i : ℕ} (hg : g ∈ pools i) :
    ∃ k, J ≤ k ∧ k ∈ phase i ∧ g ⊆ labels k := by
  obtain ⟨k, hk, hi, hgk⟩ := pool_bin_witness hg
  exact ⟨k, hk, hi, labelPool_subset hk hgk⟩

private theorem pool_subset_tilePhase {g : Pool} {i : ℕ} (hg : g ∈ pools i) :
    g ⊆ tilePhase i := by
  have hsub := subset_biUnion_of_mem id hg
  rwa [pools_cover i] at hsub

private theorem mem_pool_slot {r : Box} {n : ℕ} (hr : Row r) :
    n ∈ slotSet r ↔ M ≤ n ∧ eligible (bin r.h) (tbin n) := by
  change n ∈ choices (bin r.h) ↔ _
  rw [mem_choices_iff hr.index]
  constructor
  · rintro ⟨k, hk, he, hn⟩
    exact ⟨((mem_labels_iff hk).mp hn).1, (pool_label_bin hk hn).symm ▸ he⟩
  · rintro ⟨hn, he⟩
    have hk := pool_tail_bin hn
    exact ⟨tbin n, hk, he, (mem_labels_iff hk).mpr
      ⟨hn, bin_spec (pool_tile_height_pos n) (pool_tile_height_le_T hn)⟩⟩

private theorem pool_slots_nonempty {r : Box} (hr : Row r) : (slotSet r).Nonempty := by
  let j := bin r.h
  have hk : J ≤ j + 4 := hr.index.trans (Nat.le_add_right _ _)
  have hc := labels_card_lower hk
  obtain ⟨n, hn⟩ := card_pos.mp (show 0 < (labels (j + 4)).card by omega)
  exact ⟨n, (mem_choices_iff hr.index).mpr ⟨j + 4, hk, ⟨le_rfl, by omega⟩, hn⟩⟩

theorem two_pools (i : ℕ) (A : Multiset Box)
    (ha : ∀ r ∈ A, Row r ∧ phaseRank (bin r.h) = i) :
    let G := pools i ∪ pools (i + 1)
    (G : Set Pool).PairwiseDisjoint id ∧
      (∀ g ∈ G, g.Nonempty) ∧
      (∀ g ∈ G, ∀ n ∈ g, (tile n).w ≤ 1.002 * qTop i) ∧
      (∀ r ∈ A, (slotSet r).Nonempty ∧ slotSet r ⊆ G.biUnion id ∧
        ∀ g ∈ G, ∀ n ∈ g, n ∈ slotSet r → g ⊆ slotSet r) := by
  let G := pools i ∪ pools (i + 1)
  change (G : Set Pool).PairwiseDisjoint id ∧ _ ∧ _ ∧ _
  have hdis : (G : Set Pool).PairwiseDisjoint id := by
    rw [show (G : Set Pool) = (pools i : Set Pool) ∪ (pools (i + 1) : Set Pool) from
      coe_union _ _]
    refine (pools_disjoint i).union (pools_disjoint (i + 1)) ?_
    intro g hg g' hg' _
    exact (tilePhase_disjoint (by omega : i ≠ i + 1)).mono
      (pool_subset_tilePhase hg) (pool_subset_tilePhase hg')
  have hcover : G.biUnion id = tilePhase i ∪ tilePhase (i + 1) := by
    rw [show G = pools i ∪ pools (i + 1) from rfl, union_biUnion, pools_cover, pools_cover]
  have hnonempty : ∀ g ∈ G, g.Nonempty := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact card_pos.mp (by have h := (pools_size hg).1; omega)
    · exact card_pos.mp (by have h := (pools_size hg).1; omega)
  have hwidth : ∀ g ∈ G, ∀ n ∈ g, (tile n).w ≤ 1.002 * qTop i := by
    intro g hg n hn
    rcases mem_union.mp hg with hg | hg
    · exact tilePhase_width (pool_subset_tilePhase hg hn)
    · refine (tilePhase_width (pool_subset_tilePhase hg hn)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (b_anti (J₀_pos.trans_le (q_ge_J₀ i)) (q_strictMono.monotone (Nat.le_succ i)))
        (by norm_num)
  refine ⟨hdis, hnonempty, hwidth, ?_⟩
  intro r hrA
  obtain ⟨hr, hri⟩ := ha r hrA
  refine ⟨pool_slots_nonempty hr, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnM, he⟩ := (mem_pool_slot hr).mp hn
    have hrank := eligible_phaseRank he
    rw [hri] at hrank
    have hcases : phaseRank (tbin n) = i ∨ phaseRank (tbin n) = i + 1 := by omega
    rw [hcover]
    exact mem_union.mpr (hcases.imp
      (fun hi => mem_tilePhase_iff.mpr ⟨hnM, hi⟩)
      (fun hi => mem_tilePhase_iff.mpr ⟨hnM, hi⟩))
  · intro g hg n hn hslot
    have hbin : ∃ k, J ≤ k ∧ g ⊆ labels k := by
      rcases mem_union.mp hg with hg | hg
      · obtain ⟨k, hk, _, hgk⟩ := pools_bin hg
        exact ⟨k, hk, hgk⟩
      · obtain ⟨k, hk, _, hgk⟩ := pools_bin hg
        exact ⟨k, hk, hgk⟩
    obtain ⟨k, hk, hgk⟩ := hbin
    have he := ((mem_pool_slot hr).mp hslot).2
    rw [pool_label_bin hk (hgk hn)] at he
    intro m hm
    refine (mem_pool_slot hr).mpr ⟨((mem_labels_iff hk).mp (hgk hm)).1, ?_⟩
    simpa only [pool_label_bin hk (hgk hm)] using he

end HR
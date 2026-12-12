import HR.Account
import HR.First
import HR.RoundingSecond
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

open scoped BigOperators
open Finset

noncomputable section

namespace HR

private theorem advance_pool_subset {i : ℕ} {g : Pool} (hg : g ∈ pools i) :
    g ⊆ tilePhase i := by
  rw [← pools_cover i]
  exact subset_biUnion_of_mem id hg

private theorem advance_pools_disjoint (i : ℕ) : Disjoint (pools i) (pools (i + 1)) := by
  apply disjoint_left.mpr
  intro g hg hnext
  have hcard := (pools_size hg).1
  obtain ⟨n, hn⟩ := card_pos.mp (show 0 < g.card by omega)
  exact disjoint_left.mp (tilePhase_disjoint (Nat.ne_of_lt (Nat.lt_succ_self i)))
    (advance_pool_subset hg hn) (advance_pool_subset hnext hn)

private theorem advance_filter_count_le (p : Offer → Prop) [DecidablePred p]
    (U : Multiset Offer) (g : Pool) :
    ((U.filter p).map Prod.snd).count g ≤ (U.map Prod.snd).count g :=
  Multiset.count_le_of_le g (Multiset.map_le_map (Multiset.filter_le p U))

private theorem advance_pressure_add (A R : Multiset Box) (n : ℕ) :
    pressure (A + R) n = pressure A n + pressure R n := by
  simp only [pressure, Multiset.map_add, Multiset.sum_add]

private theorem advance_pressure_nonneg (A : Multiset Box) (n : ℕ) :
    0 ≤ pressure A n := by
  unfold pressure
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
  by_cases hr : n ∈ slotSet r
  · simpa only [ite_eq_left hr] using
      (div_nonneg zero_le_one (Nat.cast_nonneg (slotSet r).card) :
        0 ≤ (1 : ℝ) / ((slotSet r).card : ℝ))
  · simp [hr]

private theorem advance_groupBill_add (U V : Multiset Offer) (l : ℕ) :
    groupBill (U + V) l = groupBill U l + groupBill V l := by
  simp only [groupBill, Multiset.map_add, Multiset.sum_add]

private theorem advance_slotBill_add (A R : Multiset Box) (l : ℕ) :
    slotBill (A + R) l = slotBill A l + slotBill R l := by
  simp only [slotBill, Multiset.map_add, Multiset.sum_add]

private theorem advance_hitBill_add (H D : Multiset Hit) (l : ℕ) :
    hitBill (H + D) l = hitBill H l + hitBill D l := by
  simp only [hitBill, Multiset.map_add, Multiset.sum_add]

private theorem advance_spareBill_add (S E : Multiset Spare) (l : ℕ) :
    spareBill (S + E) l = spareBill S l + spareBill E l := by
  simp only [spareBill, Multiset.map_add, Multiset.sum_add]

private theorem advance_baseBill_succ (i l : ℕ) :
    baseBill (decided (i + 1)) l = baseBill (decided i) l + baseBill (tilePhase i) l := by
  rw [decided_succ]
  exact sum_union (decided_disjoint i)

/-- Plan the new slots, resolve the pools for the current phase, and carry
only the next phase's outstanding offers into the successor account. -/
theorem Account.advance {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare} (c : Account i A U H S) (R : Multiset Box)
    (hr : ∀ r ∈ R, Row r ∧ phaseRank (bin r.h) = i)
    (hp : ∀ n, pressure (A + R) n ≤ 0.98) :
    ∃ (U' : Multiset Offer) (D : Multiset Hit) (E : Multiset Spare),
      Account (i + 1) (A + R) U' (H + D) (S + E) ∧
      D.map Prod.snd + E.map Prod.fst = (tilePhase i).val := by
  classical
  let t : ℝ := 1.002 * qTop i
  have ht : 0 < t := mul_pos (by norm_num) (b_pos (J₀_pos.trans_le (q_ge_J₀ i)))
  obtain ⟨hdis, hne, hw, hslots⟩ := two_pools i R hr
  obtain ⟨Unew, hR, hnew, hnewCount, hfirst⟩ :=
    round_first (pools i ∪ pools (i + 1)) R t ht hdis hne hw hslots
  have hnewRow (a : Offer) (ha : a ∈ Unew) : a.1 ∈ R := by
    rw [← hR]
    exact Multiset.mem_map_of_mem _ ha
  let V := (U + Unew).filter fun a => a.2 ∈ pools i
  let U' := (U + Unew).filter fun a => a.2 ∉ pools i
  have hsplit : V + U' = U + Unew := Multiset.filter_add_not _ _
  have hremain : U' = Unew.filter fun a => a.2 ∈ pools (i + 1) := by
    have hnone : (U.filter fun a => a.2 ∉ pools i) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha h => h (c.waiting a ha).2.1
    change ((U + Unew).filter fun a => a.2 ∉ pools i) = _
    rw [Multiset.filter_add, hnone, zero_add]
    apply Multiset.filter_congr
    intro a ha
    exact ⟨(mem_union.mp (hnew a ha).1).resolve_left,
      fun hnext hnow => disjoint_left.mp (advance_pools_disjoint i) hnow hnext⟩
  have hV (a : Offer) (ha : a ∈ V) :
      a.1 ∈ A + R ∧ a.2 ∈ pools i ∧ a.2 ⊆ slotSet a.1 := by
    obtain ⟨hm, hg⟩ := Multiset.mem_filter.mp ha
    rcases Multiset.mem_add.mp hm with hu | hn
    · exact ⟨Multiset.mem_add.mpr (.inl (c.waiting a hu).1), hg, (c.waiting a hu).2.2⟩
    · exact ⟨Multiset.mem_add.mpr (.inr (hnewRow a hn)), hg, (hnew a hn).2⟩
  have hwaiting (a : Offer) (ha : a ∈ U') :
      a.1 ∈ A + R ∧ a.2 ∈ pools (i + 1) ∧ a.2 ⊆ slotSet a.1 := by
    rw [hremain] at ha
    obtain ⟨hm, hg⟩ := Multiset.mem_filter.mp ha
    exact ⟨Multiset.mem_add.mpr (.inr (hnewRow a hm)), hg, (hnew a hm).2⟩
  have hnextCount (g : Pool) (hg : g ∈ pools (i + 1)) (n : ℕ) (hn : n ∈ g) :
      (((U'.map Prod.snd).count g : ℕ) : ℝ) ≤ pressure (A + R) n * (g.card : ℝ) + 4 := by
    have hle : ((U'.map Prod.snd).count g : ℝ) ≤ ((Unew.map Prod.snd).count g : ℝ) := by
      rw [hremain]
      exact Nat.cast_le.mpr (advance_filter_count_le (fun a => a.2 ∈ pools (i + 1)) Unew g)
    have hnewBound := hnewCount g (mem_union_right _ hg) n hn
    rw [advance_pressure_add]
    have hnonneg := mul_nonneg (advance_pressure_nonneg A n) (Nat.cast_nonneg g.card : 0 ≤ (g.card : ℝ))
    rw [add_mul]
    linarith only [hle, hnewBound, hnonneg]
  have hVCount (g : Pool) (hg : g ∈ pools i) : (V.map Prod.snd).count g ≤ g.card := by
    have hminNat := (pools_size hg).1
    have hmin : (1024 : ℝ) ≤ (g.card : ℝ) := by exact_mod_cast hminNat
    obtain ⟨n, hn⟩ := card_pos.mp (show 0 < g.card by omega)
    have hle : ((V.map Prod.snd).count g : ℝ) ≤
        ((U.map Prod.snd).count g : ℝ) + ((Unew.map Prod.snd).count g : ℝ) := by
      have hf := advance_filter_count_le (fun a => a.2 ∈ pools i) (U + Unew) g
      have hfR : ((V.map Prod.snd).count g : ℝ) ≤ (((U + Unew).map Prod.snd).count g : ℝ) :=
        Nat.cast_le.mpr hf
      simpa only [Multiset.map_add, Multiset.count_add, Nat.cast_add] using hfR
    have holdBound := c.count g hg n hn
    have hnewBound := hnewCount g (mem_union_left _ hg) n hn
    have htotal : ((V.map Prod.snd).count g : ℝ) ≤ pressure (A + R) n * (g.card : ℝ) + 8 := by
      rw [advance_pressure_add, add_mul]
      linarith only [hle, holdBound, hnewBound]
    have hcap := mul_le_mul_of_nonneg_right (hp n) (Nat.cast_nonneg g.card : 0 ≤ (g.card : ℝ))
    have hfinal : ((V.map Prod.snd).count g : ℝ) ≤ (g.card : ℝ) := by
      linarith only [htotal, hcap, hmin]
    exact Nat.cast_le.mp hfinal
  have hsize (g : Pool) (hg : g ∈ pools i) : 0 < g.card ∧ g.card ≤ 2048 := by
    obtain ⟨hlo, hhi⟩ := pools_size hg
    omega
  obtain ⟨D, E, hDrows, hlabels, hDvalid, hsecond⟩ :=
    round_second (pools i) V (tilePhase i) t ht (pools_cover i) (pools_disjoint i) hsize
      (fun _ hn => tilePhase_width hn) (fun a ha => ⟨(hV a ha).2.1, (hV a ha).2.2⟩) hVCount
  have hrows (r : Box) (hm : r ∈ A + R) : Row r ∧ phaseRank (bin r.h) < i + 1 := by
    rcases Multiset.mem_add.mp hm with ha | hb
    · exact ⟨(c.rows r ha).1, (c.rows r ha).2.trans (Nat.lt_succ_self i)⟩
    · rw [(hr r hb).2]
      exact ⟨(hr r hb).1, Nat.lt_succ_self i⟩
  have hDrow (a : Hit) (ha : a ∈ D) : a.1 ∈ A + R := by
    have hm : a.1 ∈ V.map Prod.fst := hDrows ▸ Multiset.mem_map_of_mem _ ha
    obtain ⟨v, hv, he⟩ := Multiset.mem_map.mp hm
    exact he ▸ (hV v hv).1
  have hDlabel (a : Hit) (ha : a ∈ D) : a.2 ∈ tilePhase i := by
    rw [← Finset.mem_val, ← hlabels]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ ha))
  have hElabel (a : Spare) (ha : a ∈ E) : a.1 ∈ tilePhase i := by
    rw [← Finset.mem_val, ← hlabels]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ ha))
  refine ⟨U', D, E, ?_, hlabels⟩
  refine
    { rows := hrows
      capacity := hp
      waiting := hwaiting
      valid := ?_
      seats := ?_
      covered := ?_
      count := hnextCount
      error := ?_ }
  · intro a ha
    rcases Multiset.mem_add.mp ha with hh | hd
    · exact c.valid a hh
    · exact hDvalid a hd
  · calc
      _ = H.map Prod.fst + (D.map Prod.fst + U'.map Prod.fst) := by
        rw [Multiset.map_add, add_assoc]
      _ = H.map Prod.fst + (V + U').map Prod.fst := by rw [hDrows, Multiset.map_add]
      _ = (H.map Prod.fst + U.map Prod.fst) + Unew.map Prod.fst := by
        rw [hsplit, Multiset.map_add, add_assoc]
      _ = _ := by rw [c.seats, hR]
  · calc
      _ = (H.map Prod.snd + S.map Prod.fst) + (D.map Prod.snd + E.map Prod.fst) := by
        simp only [Multiset.map_add]
        ac_rfl
      _ = (decided i).val + (tilePhase i).val := by rw [c.covered, hlabels]
      _ = _ := by
        change ((decided i).disjUnion (tilePhase i) (decided_disjoint i)).val = _
        rw [disjUnion_eq_union, decided_succ]
  · intro l hl
    have hstage := assignment_error i l hl R Unew V (tilePhase i) D E hr
      (fun a ha => ⟨hnewRow a ha, (hnew a ha).2⟩)
      (fun a ha => ⟨(hrows _ (hV a ha).1).1, (hV a ha).2.2, advance_pool_subset (hV a ha).2.1⟩)
      (fun _ hn => mem_tilePhase_iff.mp hn)
      (fun a ha => ⟨(hrows _ (hDrow a ha)).1, hDlabel a ha, hDvalid a ha⟩)
      hElabel hfirst hsecond
    let old (m : ℕ) :=
      hitBill H m + spareBill S m + groupBill U m - baseBill (decided i) m - slotBill A m
    let step (m : ℕ) :=
      groupBill Unew m - slotBill R m +
        (hitBill D m + spareBill E m - (baseBill (tilePhase i) m + groupBill V m))
    have hterm (m : ℕ) :
        hitBill (H + D) m + spareBill (S + E) m + groupBill U' m -
          baseBill (decided (i + 1)) m - slotBill (A + R) m = old m + step m := by
      have hbill := congrArg (fun B => groupBill B m) hsplit
      change groupBill (V + U') m = groupBill (U + Unew) m at hbill
      rw [advance_groupBill_add, advance_groupBill_add] at hbill
      rw [advance_hitBill_add, advance_spareBill_add, advance_baseBill_succ, advance_slotBill_add]
      dsimp only [old, step]
      linarith only [hbill]
    calc
      _ = ∑ m ∈ window l, (old m + step m) := sum_congr rfl fun m _ => hterm m
      _ = (∑ m ∈ window l, old m) + ∑ m ∈ window l, step m := sum_add_distrib
      _ ≤ (∑ j ∈ range i, assignmentErr j l) + assignmentErr i l := add_le_add (c.error l hl) hstage
      _ = _ := (sum_range_succ _ _).symm

end HR

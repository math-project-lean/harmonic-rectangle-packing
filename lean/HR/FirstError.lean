import HR.Offers
import HR.SpectrumLocal
import HR.FreeAreaPhase
import HR.FreeAreaPools

/-! The two assignment errors are supported on the output spectrum of each stage. -/

noncomputable section

open Finset
open scoped BigOperators

namespace HR

private def AssignmentSupport (i l : ℕ) : Prop :=
  ∃ k : ℕ, J ≤ k ∧ Spectrum.InSpectrum l k ∧ (k : ℝ) ≤ 1.0201 * (q i : ℝ) + 19

open Classical in
/-- The rounding charge for a stage that can contribute to the output window. -/
noncomputable def assignmentErr (i l : ℕ) : ℝ :=
  if AssignmentSupport i l then Spectrum.roundingCost (q i) else 0

private theorem phase_index_bound {i k : ℕ} (hi : phaseRank k = i) :
    (k : ℝ) < 1.0201 * (q i : ℝ) := by
  have hk : k < q (i + 1) := phaseRank_le_iff.mp hi.le
  have hcast : (k : ℝ) < (q (i + 1) : ℝ) := by exact_mod_cast hk
  exact hcast.trans (q_step i).2.2.2

private theorem gapCost_zero_outside {i l m j k n : ℕ} {h : ℝ}
    (hl : J ≤ l) (hm : m ∈ window l) (hout : ¬ AssignmentSupport i l)
    (hj : J₀ ≤ j) (hk : J ≤ k) (hbin : InBin j h)
    (hel : eligible j k) (hn : n ∈ labels k)
    (hcap : (k : ℝ) ≤ 1.0201 * (q i : ℝ) + 19) :
    gapCost h n m = 0 := by
  unfold gapCost
  apply ite_eq_right
  intro heq
  have hgeo := eligible_tile_bounds hj hk hbin hel hn
  have htop : (above h n).h ≤ T :=
    hgeo.gap_le_T.trans (by linarith only [T_pos])
  have hmem : bin (above h n).h ∈ window l := by
    change bin (h - (tile n).h) ∈ window l
    rwa [heq]
  have hwin := (outputWindow_iff_bin_mem hl hgeo.gap_pos htop).mpr hmem
  exact hout ⟨k, hk, eligible_above_spectrum hj hk hbin hel hel hn hwin, hcap⟩

private theorem main_gapCost_zero_outside {i l m n : ℕ}
    (hl : J ≤ l) (hm : m ∈ window l) (hout : ¬ AssignmentSupport i l)
    (hk : J ≤ tbin n) (hn : n ∈ labels (tbin n))
    (hcap : (tbin n : ℝ) ≤ 1.0201 * (q i : ℝ) + 19) (d : Fin 16) :
    gapCost (mainHt n d) n m = 0 := by
  let j := tbin n - (d.val + 4)
  have hd := d.isLt
  have hk' : 45000 ≤ tbin n := hk
  have hj : J₀ ≤ j := by
    change 44981 ≤ tbin n - (d.val + 4)
    omega
  have hel : eligible j (tbin n) := by
    unfold eligible j
    exact ⟨by omega, by omega⟩
  have hbin : InBin j (mainHt n d) := by
    change InBin j (b j)
    exact ⟨b_strict (J₀_pos.trans_le hj) (Nat.lt_succ_self _), le_rfl⟩
  exact gapCost_zero_outside hl hm hout hj hk hbin hel hn hcap

private theorem Dcost_zero_of_main {n m : ℕ}
    (h : ∀ d : Fin 16, gapCost (mainHt n d) n m = 0) : Dcost n m = 0 := by
  simp only [Dcost, h, sum_const_zero, zero_div]

/-- A selected tile is close enough in index either to its row's phase or to its own phase. -/
private theorem slot_costs_zero_outside {i l m n : ℕ} {r : Box}
    (hl : J ≤ l) (hm : m ∈ window l) (hout : ¬ AssignmentSupport i l)
    (hr : Row r) (hn : n ∈ slotSet r)
    (hi : phaseRank (bin r.h) = i ∨ phaseRank (tbin n) = i) :
    gapCost r.h n m = 0 ∧ Dcost n m = 0 := by
  obtain ⟨k, hk, hel, hlabel⟩ := (mem_choices_iff hr.index).mp hn
  have hindex : tbin n = k := ((mem_labels_iff hk).mp hlabel).2.index
  subst k
  have hcap : (tbin n : ℝ) ≤ 1.0201 * (q i : ℝ) + 19 := by
    rcases hi with hi | hi
    · have hlink : (tbin n : ℝ) ≤ (bin r.h : ℝ) + 19 := by exact_mod_cast hel.2
      linarith only [hlink, phase_index_bound hi]
    · linarith only [phase_index_bound hi]
  exact ⟨gapCost_zero_outside hl hm hout ((by decide : J₀ ≤ J).trans hr.index) hk
      hr.height hel hlabel hcap,
    Dcost_zero_of_main (main_gapCost_zero_outside hl hm hout hk hlabel hcap)⟩

private theorem main_cost_zero_in_phase {i l m n : ℕ}
    (hl : J ≤ l) (hm : m ∈ window l) (hout : ¬ AssignmentSupport i l)
    (hn : M ≤ n ∧ phaseRank (tbin n) = i) (d : Fin 16) :
    gapCost (mainHt n d) n m = 0 := by
  obtain ⟨k, hk, hlabel⟩ := mem_biUnion.mp (mem_tilePhase_iff.mpr hn)
  have hJ : J ≤ k := (le_max_left J (q i)).trans (mem_Ico.mp hk).1
  have hindex : tbin n = k := ((mem_labels_iff hJ).mp hlabel).2.index
  subst k
  exact main_gapCost_zero_outside hl hm hout hJ hlabel
    (by linarith only [phase_index_bound hn.2]) d

private theorem meanDelta_zero_of_costs {r : Box} {g : Pool} {m : ℕ}
    (h : ∀ n ∈ g, gapCost r.h n m = 0 ∧ Dcost n m = 0) : meanDelta (r, g) m = 0 := by
  unfold meanDelta
  rw [sum_eq_zero (fun n hn => by rw [(h n hn).1, (h n hn).2, sub_self]), zero_div]

private theorem bill_sum_zero {α : Type} (A : Multiset α) (f : α → ℝ)
    (h : ∀ a ∈ A, f a = 0) : (A.map f).sum = 0 := by
  rw [Multiset.map_congr (g := fun _ => (0 : ℝ)) rfl h]
  simp

/-- The two actual rounding discrepancies in an output window fit its stage charge. -/
theorem assignment_error (i l : ℕ) (hl : J ≤ l) (A : Multiset Box)
    (U V : Multiset Offer) (N : Finset ℕ) (H : Multiset Hit) (S : Multiset Spare)
    (ha : ∀ r ∈ A, Row r ∧ phaseRank (bin r.h) = i)
    (hu : ∀ a ∈ U, a.1 ∈ A ∧ a.2 ⊆ slotSet a.1)
    (hv : ∀ a ∈ V, Row a.1 ∧ a.2 ⊆ slotSet a.1 ∧ a.2 ⊆ N)
    (hn : ∀ n ∈ N, M ≤ n ∧ phaseRank (tbin n) = i)
    (hh : ∀ a ∈ H, Row a.1 ∧ a.2 ∈ N ∧ a.2 ∈ slotSet a.1)
    (hs : ∀ a ∈ S, a.1 ∈ N)
    (he₁ : ∀ m, |groupBill U m - slotBill A m| ≤ 8 * (1.002 * qTop i))
    (he₂ : ∀ m, |hitBill H m + spareBill S m - (baseBill N m + groupBill V m)| ≤
      46 * (1.002 * qTop i)) :
    (∑ m ∈ window l, (groupBill U m - slotBill A m +
      (hitBill H m + spareBill S m - (baseBill N m + groupBill V m)))) ≤
      assignmentErr i l := by
  classical
  by_cases hsupport : AssignmentSupport i l
  · have hcard : ((window l).card : ℝ) = 16 := by
      have hc : (window l).card = 16 := by rw [window, Nat.card_Ico]; omega
      exact_mod_cast hc
    calc
      _ ≤ ∑ _m ∈ window l, 54 * (1.002 * qTop i) := sum_le_sum fun m _ => by
        have hfirst := (le_abs_self _).trans (he₁ m)
        have hsecond := (le_abs_self _).trans (he₂ m)
        linarith only [hfirst, hsecond]
      _ ≤ assignmentErr i l := by
        rw [assignmentErr, ite_eq_left hsupport, sum_const, nsmul_eq_mul, hcard]
        change 16 * (54 * (1.002 * b (q i))) ≤ 58 * 1.002 * 16 * b (q i)
        linarith only [(b_pos (J₀_pos.trans_le (q_ge_J₀ i))).le]
  · have hterms (m : ℕ) (hm : m ∈ window l) :
        groupBill U m - slotBill A m +
          (hitBill H m + spareBill S m - (baseBill N m + groupBill V m)) = 0 := by
      have hfirst : groupBill U m = 0 := bill_sum_zero _ _ fun a hmem => by
        obtain ⟨ha', hsub⟩ := hu a hmem
        obtain ⟨hr, hi⟩ := ha a.1 ha'
        exact meanDelta_zero_of_costs fun n hng =>
          slot_costs_zero_outside hl hm hsupport hr (hsub hng) (.inl hi)
      have hslot : slotBill A m = 0 := bill_sum_zero _ _ fun r hmem => by
        obtain ⟨hr, hi⟩ := ha r hmem
        exact meanDelta_zero_of_costs fun _ hn' =>
          slot_costs_zero_outside hl hm hsupport hr hn' (.inl hi)
      have hsecond : groupBill V m = 0 := bill_sum_zero _ _ fun a hmem => by
        obtain ⟨hr, hslot, hN⟩ := hv a hmem
        exact meanDelta_zero_of_costs fun n hng =>
          slot_costs_zero_outside hl hm hsupport hr (hslot hng) (.inr (hn n (hN hng)).2)
      have hhit : hitBill H m = 0 := bill_sum_zero _ _ fun a hmem => by
        obtain ⟨hr, hN, hslot⟩ := hh a hmem
        exact (slot_costs_zero_outside hl hm hsupport hr hslot (.inr (hn a.2 hN).2)).1
      have hmain (n : ℕ) (hN : n ∈ N) (d : Fin 16) : gapCost (mainHt n d) n m = 0 :=
        main_cost_zero_in_phase hl hm hsupport (hn n hN) d
      have hspare : spareBill S m = 0 :=
        bill_sum_zero _ _ fun a hmem => hmain a.1 (hs a hmem) a.2
      have hbase : baseBill N m = 0 :=
        sum_eq_zero fun n hN => Dcost_zero_of_main (hmain n hN)
      simp only [hfirst, hslot, hsecond, hhit, hspare, hbase, sub_self, add_zero]
    rw [sum_eq_zero hterms, assignmentErr, ite_eq_right hsupport]

/-- Charge the fractional and supported rounding terms in one application of the spectrum bound. -/
theorem assignment_total (n l : ℕ) (hl : J ≤ l) (K : Finset ℕ)
    (hk : ∀ k ∈ K, J ≤ k ∧ Spectrum.InSpectrum l k) :
    (∑ k ∈ K, Spectrum.fractionalCost l k) + (∑ i ∈ Finset.range n, assignmentErr i l) <
      0.84 * L l := by
  classical
  let R := (Finset.range n).filter fun i => AssignmentSupport i l
  have hsum : (∑ i ∈ Finset.range n, assignmentErr i l) =
      ∑ i ∈ R, Spectrum.roundingCost (q i) := by
    change _ = ∑ i ∈ (Finset.range n).filter (fun i => AssignmentSupport i l),
      Spectrum.roundingCost (q i)
    rw [sum_filter]
    rfl
  rw [hsum]
  refine Spectrum.total_charge hl K R q hk (fun i _ => q_ge_J₀ i) ?_ ?_
  · intro r _ s _ hrs
    have hcast : (q (r + 1) : ℝ) ≤ (q s : ℝ) := by
      exact_mod_cast q_strictMono.monotone (Nat.succ_le_of_lt hrs)
    exact (q_step r).2.2.1.trans hcast
  · intro r hr
    exact (mem_filter.mp hr).2

theorem assignmentErr_nonneg (i l : ℕ) : 0 ≤ assignmentErr i l := by
  unfold assignmentErr
  split
  · change 0 ≤ (58 * 1.002 * 16 : ℝ) * b (q i)
    exact mul_nonneg (by norm_num) (b_pos (J₀_pos.trans_le (q_ge_J₀ i))).le
  · exact le_rfl

end HR


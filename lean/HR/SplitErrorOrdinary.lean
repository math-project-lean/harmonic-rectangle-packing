import HR.Seed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! End budgets and window separation for ordinary rows created by tile placements. -/

noncomputable section

namespace HR

open Finset

def newR (r : Box) := r.h + (60 / (bin r.h : ℝ)) * r.w

def Spawn (n : ℕ) (r : Box) :=
  M ≤ n ∧ Row r ∧ r.w = (tile n).w ∧ r.h < 60.11*T/J ∧
    r.h^3*(n : ℝ)^4 ≤ 0.00134^3*(M : ℝ)

private theorem cast_M_pos : 0 < (M : ℝ) := by exact_mod_cast M_pos

private theorem T_eq_inv_M : T = 1 / (M : ℝ) := by rw [castM, T]

private theorem spawn_height_normalized {n : ℕ} {r : Box} (h : Spawn n r) :
    r.h / T ≤ 0.00134 * ((M : ℝ) / (n : ℝ))^(4/3 : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast M_pos.trans_le h.1
  have hu : 0 < (M : ℝ) / (n : ℝ) := div_pos cast_M_pos hn
  have hH := h.2.1.1
  have hp : (((M : ℝ) / (n : ℝ))^(4/3 : ℝ))^3 = ((M : ℝ) / (n : ℝ))^4 := by
    rw [← Real.rpow_mul_natCast hu.le, show (4/3 : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ (div_nonneg hH.le T_pos.le)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.00134) (Real.rpow_nonneg hu.le (4/3 : ℝ)))
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow, hp, div_pow (M : ℝ) (n : ℝ) 4, ← mul_div_assoc, le_div_iff₀ (pow_pos hn 4)]
  calc
    _ = (r.h^3 * (n : ℝ)^4) * (M : ℝ)^3 := by
      simp only [T_eq_inv_M, div_eq_mul_inv, one_mul, inv_inv]
      ring
    _ ≤ ((0.00134 : ℝ)^3 * (M : ℝ)) * (M : ℝ)^3 :=
      mul_le_mul_of_nonneg_right h.2.2.2.2 (by positivity)
    _ = _ := by ring

private theorem spawn_height_le {n : ℕ} {r : Box} (h : Spawn n r) :
    r.h ≤ 0.00134 * (M : ℝ)^((4/3 : ℝ)-1) * (n : ℝ)^(-(4/3) : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast M_pos.trans_le h.1
  calc
    _ ≤ (0.00134 * ((M : ℝ) / (n : ℝ))^(4/3 : ℝ)) * T :=
      (div_le_iff₀ T_pos).mp (spawn_height_normalized h)
    _ = _ := by
      rw [Real.div_rpow cast_M_pos.le hn.le, T_eq_inv_M,
        Real.rpow_sub_one cast_M_pos.ne', Real.rpow_neg hn.le]
      ring

private theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [show (1/3 : ℝ) = (↑(3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)]

private theorem row_bin_factor_le {r : Box} (hr : Row r) :
    60 / (bin r.h : ℝ) ≤ 0.00135 * (r.h / T)^(1/3 : ℝ) := by
  let j := bin r.h
  have hJ : 0 < (J : ℝ) := by exact_mod_cast J_pos
  have hjJ : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hr.index
  have hj : 0 < (j : ℝ) := hJ.trans_le hjJ
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hHt : 0 ≤ r.h / T := div_nonneg hr.1.le T_pos.le
  have hc : ((J : ℝ) / ((j : ℝ) + 1))^3 ≤ r.h / T := by
    apply (le_div_iff₀ T_pos).2
    have he : ((J : ℝ) / ((j : ℝ) + 1))^3 * T = b (j + 1) := by
      unfold b B T
      push_cast
      rw [div_pow]
      ring
    rw [he]
    exact hr.height.1.le
  have hroot : (J : ℝ) / ((j : ℝ) + 1) ≤ (r.h / T)^(1/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hHt _) (by decide : 3 ≠ 0)).mp
    rwa [cube_root_cube hHt]
  have hfactor : 60 / (J : ℝ) * (((j : ℝ) + 1) / (j : ℝ)) ≤ 0.00135 := by
    have hquot : 1 / (j : ℝ) ≤ 1 / (J : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hJ hjJ
    calc
      _ = 60 / (J : ℝ) * (1 + 1 / (j : ℝ)) := by rw [add_div, div_self hj.ne']
      _ ≤ 60 / (J : ℝ) * (1 + 1 / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hquot) (by positivity)
      _ ≤ _ := by norm_num [J]
  change 60 / (j : ℝ) ≤ _
  calc
    _ = (60 / (J : ℝ) * (((j : ℝ) + 1) / (j : ℝ))) * ((J : ℝ) / ((j : ℝ) + 1)) := by
      field_simp [hJ.ne', hj.ne', hj1.ne']
    _ ≤ 0.00135 * ((J : ℝ) / ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by norm_num)

private theorem spawn_extra_le {n : ℕ} {r : Box} (h : Spawn n r) :
    (60 / (bin r.h : ℝ)) * r.w ≤
      (0.00135 * 0.1103) * (M : ℝ)^((13/9 : ℝ)-1) * (n : ℝ)^(-(13/9) : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast M_pos.trans_le h.1
  let u := (M : ℝ) / (n : ℝ)
  have hu : 0 ≤ u := div_nonneg cast_M_pos.le hn.le
  have hr : Row r := h.2.1
  have hthird : (r.h / T)^(1/3 : ℝ) ≤ (0.00134 * u^(4/3 : ℝ))^(1/3 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg hr.1.le T_pos.le) (spawn_height_normalized h) (by norm_num)
  have hroot : (0.00134 : ℝ)^(1/3 : ℝ) ≤ 0.1103 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [cube_root_cube (by norm_num : (0 : ℝ) ≤ 0.00134)]
    norm_num
  have hnexp : (n : ℝ)^(-(13/9) : ℝ) = ((n : ℝ)^(4/9 : ℝ))⁻¹ * (1 / (n : ℝ)) := by
    rw [Real.rpow_neg hn.le, show (13/9 : ℝ) = 4/9 + 1 by norm_num, Real.rpow_add_one hn.ne']
    rw [one_div, mul_inv_rev, mul_comm]
  rw [h.2.2.1, show (tile n).w = 1 / (n : ℝ) from rfl]
  calc
    _ ≤ (0.00135 * (r.h / T)^(1/3 : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (row_bin_factor_le hr) (by positivity)
    _ ≤ (0.00135 * (0.00134 * u^(4/3 : ℝ))^(1/3 : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthird (by norm_num)) (by positivity)
    _ = (0.00135 * (0.00134 : ℝ)^(1/3 : ℝ)) * u^(4/9 : ℝ) * (1 / (n : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 0.00134) (Real.rpow_nonneg hu _),
        ← Real.rpow_mul hu, show (4/3 : ℝ) * (1/3 : ℝ) = 4/9 by norm_num]
      ring
    _ ≤ (0.00135 * 0.1103) * u^(4/9 : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num))
          (Real.rpow_nonneg hu _)) (by positivity)
    _ = _ := by
      dsimp [u]
      rw [Real.div_rpow cast_M_pos.le hn.le, show (13/9 : ℝ) - 1 = 4/9 by norm_num, hnexp]
      ring

private theorem sum_nat_rpow_le_interval (m k : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    {p : ℝ} (hp : p ≤ 0) :
    (∑ n ∈ Ico m k, ((n + 1 : ℕ) : ℝ)^p) ≤ ∫ x in (m : ℝ)..(k : ℝ), x^p := by
  have hpos (n : ℕ) (hn : n ∈ Set.Ico m k) : 0 < (n : ℝ) := by
    exact_mod_cast hm.trans_le hn.1
  have hstep (n : ℕ) : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hint (n : ℕ) (hn : n ∈ Set.Ico m k) :
      IntervalIntegrable (fun x : ℝ => x^p) MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr
      (Set.notMem_uIcc_of_lt (hpos n hn) ((hpos n hn).trans_le (hstep n))))
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) hmk hint]
  apply sum_le_sum
  intro n hn
  have hn' : n ∈ Set.Ico m k := mem_Ico.mp hn
  calc
    _ = ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ)^p := by
      rw [Nat.cast_add, Nat.cast_one, integral_const_on_unit_interval]
    _ ≤ _ := intervalIntegral.integral_mono_on (hstep n) intervalIntegrable_const (hint n hn')
      (fun x hx => Real.rpow_le_rpow_of_nonpos ((hpos n hn').trans_le hx.1) hx.2 hp)

/-- Integral comparison for any finite set of eligible tile labels. -/
private theorem weighted_power_sum_le (F : Finset ℕ) (hF : ∀ n ∈ F, M ≤ n)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) :
    (∑ n ∈ F, C * (M : ℝ)^(p-1) * (n : ℝ)^(-p)) ≤
      C * (1 / (M : ℝ) + 1 / (p-1)) := by
  let K := max M (F.sup id)
  have hK : M ≤ K := le_max_left _ _
  have hKr : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hsub : F ⊆ Icc M K :=
    fun n hn => mem_Icc.mpr ⟨hF n hn, (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩
  have hsumI := sum_nat_rpow_le_interval M K M_pos hK (p := -p) (by linarith only [hp])
  have hzero := Set.notMem_uIcc_of_lt cast_M_pos (cast_M_pos.trans_le hKr)
  have hIntegral : (∫ x in (M : ℝ)..(K : ℝ), x^(-p)) ≤
      (M : ℝ)^(-(p-1)) / (p-1) := by
    calc
      _ = ((M : ℝ)^(-(p-1)) - (K : ℝ)^(-(p-1))) / (p-1) := by
        rw [integral_rpow (Or.inr ⟨by linarith only [hp], hzero⟩),
          show -p + 1 = -(p-1) by ring, div_neg, ← neg_div, neg_sub]
      _ ≤ _ := div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (cast_M_pos.le.trans hKr) _)) (sub_nonneg.mpr hp.le)
  have hsum : (∑ n ∈ F, (n : ℝ)^(-p)) ≤ (M : ℝ)^(-p) + (M : ℝ)^(-(p-1)) / (p-1) := by
    calc
      _ ≤ ∑ n ∈ Icc M K, (n : ℝ)^(-p) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (M : ℝ)^(-p) + ∑ n ∈ Ico M K, ((n + 1 : ℕ) : ℝ)^(-p) := by
        have hK' : M < K + 1 := Nat.lt_succ_of_le hK
        rw [← Finset.Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot hK',
          sum_Ico_add' (fun n : ℕ => (n : ℝ)^(-p)) M K 1]
      _ ≤ _ := add_le_add (le_refl _) (hsumI.trans hIntegral)
  have hfirst : (M : ℝ)^(p-1) * (M : ℝ)^(-p) = 1 / (M : ℝ) := by
    rw [← Real.rpow_add cast_M_pos, show p-1 + -p = -1 by ring, Real.rpow_neg_one, one_div]
  have htail : (M : ℝ)^(p-1) * (M : ℝ)^(-(p-1)) = 1 := by
    rw [← Real.rpow_add cast_M_pos, add_neg_cancel, Real.rpow_zero]
  calc
    _ = (C * (M : ℝ)^(p-1)) * ∑ n ∈ F, (n : ℝ)^(-p) := by rw [mul_sum]
    _ ≤ (C * (M : ℝ)^(p-1)) * ((M : ℝ)^(-p) + (M : ℝ)^(-(p-1)) / (p-1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [mul_assoc, mul_add ((M : ℝ)^(p-1)), ← mul_div_assoc, hfirst, htail]

private theorem spawn_sum_le {N : Multiset ℕ} {G : Multiset Box}
    (h : Multiset.Rel Spawn N G) (f : ℕ → ℝ) (g : Box → ℝ)
    (hfg : ∀ {n r}, Spawn n r → g r ≤ f n) : (G.map g).sum ≤ (N.map f).sum := by
  induction h with
  | zero => simp
  | cons hs _ ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons] using add_le_add (hfg hs) ih

/-- End contributions of all fresh ordinary rows, charged once per spawning label. -/
theorem new_budget {N : Multiset ℕ} {G : Multiset Box} (hn : N.Nodup)
    (h : Multiset.Rel Spawn N G) : (G.map newR).sum ≤ 0.0045 ∧ shortSum G ≤ 0.0041 := by
  let F : Finset ℕ := ⟨N, hn⟩
  have hF : ∀ n ∈ F, M ≤ n := by
    intro n hn'
    obtain ⟨r, _, hs⟩ := Multiset.exists_mem_of_rel_of_mem h (show n ∈ N from hn')
    exact hs.1
  have hHeight : (G.map Box.h).sum < 0.00403 := by
    calc
      _ ≤ ∑ n ∈ F, 0.00134 * (M : ℝ)^((4/3 : ℝ)-1) * (n : ℝ)^(-(4/3) : ℝ) :=
        spawn_sum_le h _ _ (fun hs => spawn_height_le hs)
      _ ≤ (0.00134 : ℝ) * (1 / (M : ℝ) + 1 / (4/3-1)) :=
        weighted_power_sum_le F hF (by norm_num) (by norm_num)
      _ < _ := by norm_num [M]
  have hExtra : (G.map (fun r => (60 / (bin r.h : ℝ)) * r.w)).sum < 0.00046 := by
    calc
      _ ≤ ∑ n ∈ F, (0.00135 * 0.1103) * (M : ℝ)^((13/9 : ℝ)-1) * (n : ℝ)^(-(13/9) : ℝ) :=
        spawn_sum_le h _ _ (fun hs => spawn_extra_le hs)
      _ ≤ (0.00135 * 0.1103 : ℝ) * (1 / (M : ℝ) + 1 / (13/9-1)) :=
        weighted_power_sum_le F hF (by norm_num) (by norm_num)
      _ < _ := by norm_num [M]
  constructor
  · unfold newR
    rw [Multiset.sum_map_add]
    linarith only [hHeight, hExtra]
  · exact hHeight.le.trans (by norm_num)

private theorem window_height_ratio (l : ℕ) (hl : J ≤ l) :
    b l ≤ (60.4 / 60.11 : ℝ) * b (l + 16) := by
  have hJ : 0 < (J : ℝ) := by exact_mod_cast J_pos
  have hlr : (J : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlpos : 0 < (l : ℝ) := hJ.trans_le hlr
  have hlin : (l : ℝ) + 16 ≤ (1 + 16 / (J : ℝ)) * (l : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 16 / (J : ℝ) by positivity)
    have he : 16 / (J : ℝ) * (J : ℝ) = 16 := by field_simp [hJ.ne']
    rw [he] at hm
    linarith only [hm]
  have hc : ((l : ℝ) + 16)^3 ≤ (60.4 / 60.11 : ℝ) * (l : ℝ)^3 := by
    calc
      _ ≤ ((1 + 16 / (J : ℝ)) * (l : ℝ))^3 := pow_le_pow_left₀ (by positivity) hlin 3
      _ = (1 + 16 / (J : ℝ))^3 * (l : ℝ)^3 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [J]) (by positivity)
  unfold b
  push_cast
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hlpos 3) (by positivity)).2
  calc
    _ ≤ B * ((60.4 / 60.11 : ℝ) * (l : ℝ)^3) := mul_le_mul_of_nonneg_left hc B_pos.le
    _ = _ := by ring

private theorem window_separates {l n : ℕ} (hl : J ≤ l) {r s : Box}
    (hr : initialOrd r) (hs : Spawn n s)
    (ha : bin r.h ∈ window l) (hg : bin s.h ∈ window l) : False := by
  have hr' : r.h ≤ b l :=
    hr.1.height.2.trans (b_anti (J_pos.trans_le hl) (mem_Ico.mp ha).1)
  have hsIdx : bin s.h + 1 ≤ l + 16 := (mem_Ico.mp hg).2
  have hs' : b (l + 16) < s.h :=
    (b_anti (Nat.succ_pos _) hsIdx).trans_lt (bin_lower hs.2.1.1)
  have hscale := mul_lt_mul_of_pos_left (hs'.trans hs.2.2.2.1)
    (by norm_num : (0 : ℝ) < 60.4 / 60.11)
  have he : (60.4 / 60.11 : ℝ) * (60.11 * T / J) = 60.4 * T / J := by ring
  rw [he] at hscale
  exact (lt_irrefl _) ((hr.2.trans_le (hr'.trans (window_height_ratio l hl))).trans hscale)

private theorem load_eq_zero_of_no_row {l : ℕ} {S : Multiset Box}
    (h : ∀ r ∈ S, bin r.h ∉ window l) : load l S = 0 := by
  induction S using Multiset.induction_on with
  | empty => exact load_zero l
  | cons r S ih =>
    have hr := h r (Multiset.mem_cons_self _ _)
    rw [load_cons, weight, ite_eq_right hr, zero_add]
    exact ih (fun s hs => h s (Multiset.mem_cons_of_mem hs))

/-- Window separation lets the ordinary load use the larger of the two budgets. -/
theorem ordinary_load {A G : Multiset Box} {N : Multiset ℕ}
    (ha : ∀ r ∈ A, initialOrd r) (h : Multiset.Rel Spawn N G)
    (hA : ∀ l, J ≤ l → load l A ≤ 0.87) (hG : ∀ l, J ≤ l → load l G ≤ 0.84)
    (l : ℕ) (hl : J ≤ l) : load l (A+G) ≤ 0.87 := by
  by_cases hActive : ∃ r ∈ A, bin r.h ∈ window l
  · obtain ⟨r, hr, hwin⟩ := hActive
    have hGzero : load l G = 0 := by
      apply load_eq_zero_of_no_row
      intro s hs hswin
      obtain ⟨n, _, hspawn⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr h) hs
      exact window_separates hl (ha r hr) hspawn hwin hswin
    rw [load_add, hGzero, add_zero]
    exact hA l hl
  · have hAzero : load l A = 0 :=
      load_eq_zero_of_no_row (fun r hr hw => hActive ⟨r, hr, hw⟩)
    rw [load_add, hAzero, zero_add]
    exact (hG l hl).trans (by norm_num)

end HR

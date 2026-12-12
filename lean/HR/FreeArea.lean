import HR.Bins
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace HR

open Finset

private theorem area_tiles_sum (P : Finset ℕ) :
    area (P.val.map tile) = ∑ n ∈ P, (tile n).area := by
  unfold area
  rw [Multiset.map_map]
  rfl

private theorem tile_area_telescopes {n : ℕ} (hn : 1 ≤ n) :
    (tile n).area = 1 / (n : ℝ) - 1 / (n + 1 : ℕ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < (n : ℝ) + 1 := by positivity
  simp only [tile, Box.area, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The total area of the first positive labels telescopes at the next label. -/
theorem tile_prefix_area (m : ℕ) (hm : 1 ≤ m) :
    area ((Finset.Ico 1 m).val.map tile) = 1 - 1 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hp : 1 ≤ m
    · rw [area_tiles_sum, Nat.Ico_succ_right_eq_insert_Ico hp,
        Finset.sum_insert (by simp), ← area_tiles_sum, ih hp, tile_area_telescopes hp]
      ring
    · have hz : m = 0 := by omega
      subst m
      norm_num [area_tiles_sum]

private theorem tile_area_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ n ∈ Q, 1 ≤ n) :
    area (P.val.map tile) ≤ area (Q.val.map tile) := by
  rw [area_tiles_sum, area_tiles_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hPQ (by
    intro n hn _
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hQ n hn)
    unfold tile Box.area
    positivity)

private theorem b_lt_one {j : ℕ} (hj : J₀ ≤ j) : b j < 1 :=
  (b_anti J₀_pos hj).trans_lt (by norm_num [b, B, J, J₀])

/-- A height cutoff has positive labels below it in height starting at label m. -/
private theorem exists_tile_cutoff {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) < 1 / h ∧ 1 / h ≤ (m : ℝ) + 1 := by
  have hlarge : (1 : ℝ) < 1 / h := (lt_div_iff₀ hh).2 (by simpa)
  have hceil : 1 < ⌈1 / h⌉₊ := Nat.lt_ceil.mpr (by simpa using hlarge)
  let m : ℕ := ⌈1 / h⌉₊ - 1
  have hsucc : m + 1 = ⌈1 / h⌉₊ := by dsimp [m]; omega
  refine ⟨m, by omega, Nat.lt_ceil.mp (by omega), ?_⟩
  exact (Nat.le_ceil (1 / h)).trans_eq (by rw [← hsucc]; push_cast; rfl)

private theorem b_twenty_lower {j : ℕ} (hj : J₀ ≤ j) :
    (0.998 : ℝ) * b j < b (j + 20) := by
  have hj' : 44981 ≤ j := hj
  have hJ : (44981 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'
  have hpos : 0 < (j : ℝ) := by linarith only [hJ]
  have hpos' : 0 < (j : ℝ) + 20 := by positivity
  have h20 : (j : ℝ) + 20 ≤ (1.0005 : ℝ) * (j : ℝ) := by linarith only [hJ]
  have hpow : ((j : ℝ) + 20)^3 ≤ ((1.0005 : ℝ) * (j : ℝ))^3 := by gcongr
  have hBp := B_pos
  unfold b
  push_cast
  apply (lt_div_iff₀ (pow_pos hpos' 3)).2
  calc
    (0.998 : ℝ) * (B / (j : ℝ)^3) * ((j : ℝ) + 20)^3
        ≤ (0.998 : ℝ) * (B / (j : ℝ)^3) * ((1.0005 : ℝ) * (j : ℝ))^3 := by gcongr
    _ = (0.998 : ℝ) * (1.0005 : ℝ)^3 * B := by field_simp
    _ < B := by nlinarith only [B_pos]

/-- Placing only the initial labels and tiles strictly above the later height
cutoff leaves the stated area available. -/
theorem tail_area_lower {j : ℕ} (hj : J₀ ≤ j) {P : Finset ℕ}
    (hp : ∀ n ∈ P, 1 ≤ n ∧ (n < M ∨ b (j + 20) < (tile n).h)) :
    (0.998 : ℝ) * b j < 1 - area (P.val.map tile) := by
  have hb := b_pos (show 0 < j + 20 by omega)
  obtain ⟨m, hm, hlt, hle⟩ := exists_tile_cutoff hb (b_lt_one (by omega))
  have hJ : J < j + 20 := by
    have h : 44981 ≤ j := hj
    change 45000 < j + 20
    omega
  have hMb : b (j + 20) < 1 / (M : ℝ) := by
    simpa only [b_J, castM, T] using b_strict J_pos hJ
  have hMR : 0 < (M : ℝ) := by exact_mod_cast M_pos
  have hM : (M : ℝ) < 1 / b (j + 20) :=
    (lt_div_iff₀ hb).2 (by simpa [mul_comm] using (lt_div_iff₀ hMR).1 hMb)
  have hsub : P ⊆ Finset.Ico 1 m := by
    intro n hn
    obtain ⟨hn1, hr⟩ := hp n hn
    refine Finset.mem_Ico.mpr ⟨hn1, ?_⟩
    by_contra! hmn
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hN : 1 / b (j + 20) ≤ (n : ℝ) + 1 :=
      by linarith only [hle, hmnR]
    rcases hr with hnm | hh
    · have hnM : (n : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast (show n + 1 ≤ M by omega)
      exact (hM.trans_le hN).not_ge hnM
    · have ht : (tile n).h ≤ b (j + 20) := by
        change 1 / ((n : ℝ) + 1) ≤ b (j + 20)
        exact (div_le_iff₀ (by positivity)).2 (by
          simpa [mul_comm] using (div_le_iff₀ hb).1 hN)
      exact hh.not_ge ht
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hinv : b (j + 20) ≤ 1 / (m : ℝ) :=
    (le_div_iff₀ hmR).2 (by simpa [mul_comm] using ((lt_div_iff₀ hb).1 hlt).le)
  have ha := tile_area_mono hsub (fun n hn => (Finset.mem_Ico.mp hn).1)
  rw [tile_prefix_area m hm] at ha
  exact (b_twenty_lower hj).trans_le (hinv.trans (by linarith only [ha]))

/-- Placing all the labels above the cutoff gives the complementary area bound. -/
theorem tail_area_upper {j : ℕ} {P : Finset ℕ} (hj : J₀ ≤ j)
    (hp : ∀ n ∈ P, 1 ≤ n)
    (hh : ∀ n, 1 ≤ n → n < M ∨ b j < (tile n).h → n ∈ P) :
    1 - area (P.val.map tile) ≤ b j / (1 - b j) := by
  have hb := b_pos (J₀_pos.trans_le hj)
  have h1 := b_lt_one hj
  obtain ⟨m, hm, hlt, hle⟩ := exists_tile_cutoff hb h1
  have hsub : Finset.Ico 1 m ⊆ P := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := Finset.mem_Ico.mp hn
    apply hh n hn1
    right
    have hnmR : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show n + 1 ≤ m by omega)
    change b j < 1 / ((n : ℝ) + 1)
    exact (lt_div_iff₀ (by positivity)).2 (by
      simpa [mul_comm] using (lt_div_iff₀ hb).1 (hnmR.trans_lt hlt))
  have ha := tile_area_mono hsub hp
  rw [tile_prefix_area m hm] at ha
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hscale : 1 - b j ≤ (m : ℝ) * b j := by
    have hdiff : 1 / b j - 1 ≤ (m : ℝ) := by linarith only [hle]
    calc
      1 - b j = (1 / b j - 1) * b j := by field_simp
      _ ≤ (m : ℝ) * b j := mul_le_mul_of_nonneg_right hdiff hb.le
  exact (show 1 - area (P.val.map tile) ≤ 1 / (m : ℝ) by linarith only [ha]).trans
    ((div_le_div_iff₀ hmR (sub_pos.mpr h1)).2 (by simpa [mul_comm] using hscale))

private def areaWindowCoeff (l : ℕ) : ℝ := 48 * B / (l : ℝ)^4

private theorem areaWindowCoeff_nonneg (l : ℕ) : 0 ≤ areaWindowCoeff l := by
  unfold areaWindowCoeff
  exact div_nonneg (mul_nonneg (by norm_num) B_pos.le) (by positivity)

private theorem weight_nonneg (l : ℕ) {r : Box} (hr : Row r) : 0 ≤ weight l r := by
  unfold weight
  split
  · have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
    positivity
  · exact le_rfl

private theorem row_area_le_window {l : ℕ} (hl : 0 < l) {r : Box} (hr : Row r)
    (hin : bin r.h ∈ window l) :
    r.area ≤ areaWindowCoeff l * weight l r := by
  have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
  have hli : l ≤ bin r.h := (Finset.mem_Ico.mp hin).1
  have hheight : r.h ≤ b l := hr.height.2.trans (b_anti hl hli)
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hcast : (l : ℝ) ≤ (bin r.h : ℝ) := by exact_mod_cast hli
  have hscale : r.w ≤ (bin r.h : ℝ) * r.w / (l : ℝ) :=
    (le_div_iff₀ hlR).2 (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hcast hw)
  calc
    r.area = r.w * r.h := rfl
    _ ≤ r.w * b l := mul_le_mul_of_nonneg_left hheight hw
    _ ≤ ((bin r.h : ℝ) * r.w / (l : ℝ)) * b l :=
      mul_le_mul_of_nonneg_right hscale (b_pos hl).le
    _ = areaWindowCoeff l * weight l r := by
      rw [weight, ite_eq_left hin]
      unfold areaWindowCoeff b
      field_simp

private theorem area_window_step {v : ℕ} (hv : 0 < v) :
    areaWindowCoeff (v + 16) ≤ b v - b (v + 16) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hv16 : 0 < (v : ℝ) + 16 := by positivity
  have he : b v - b (v + 16) - areaWindowCoeff (v + 16) =
      B * (1536 * (v : ℝ)^2 + 16384 * (v : ℝ) + 65536) /
        ((v : ℝ)^3 * ((v : ℝ) + 16)^4) := by
    unfold areaWindowCoeff b
    push_cast
    field_simp
    ring
  have hB := B_pos
  have hnonneg : 0 ≤ b v - b (v + 16) - areaWindowCoeff (v + 16) := by
    rw [he]
    positivity
  exact sub_nonneg.mp hnonneg

private theorem area_window_sum_succ {u : ℕ} (hu : 0 < u) (N : ℕ) :
    ∑ d ∈ range (N + 1), areaWindowCoeff (u + 16 * d) ≤
      areaWindowCoeff u + b u - b (u + 16 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := area_window_step (v := u + 16 * N) (by omega)
    have he : u + 16 * (N + 1) = (u + 16 * N) + 16 := by omega
    rw [show N.succ + 1 = (N + 1) + 1 from rfl, Finset.sum_range_succ, he]
    linarith only [ih, hstep]

private theorem area_window_sum_le {u : ℕ} (hu : 0 < u) (N : ℕ) :
    ∑ d ∈ range N, areaWindowCoeff (u + 16 * d) ≤ (1 + 48 / (u : ℝ)) * b u := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  cases N with
  | zero =>
    rw [range_zero, sum_empty]
    exact mul_nonneg (by positivity) (b_pos hu).le
  | succ N =>
    calc
      _ ≤ areaWindowCoeff u + b u - b (u + 16 * N) := area_window_sum_succ hu N
      _ ≤ areaWindowCoeff u + b u := sub_le_self _ (b_pos (by omega)).le
      _ = (1 + 48 / (u : ℝ)) * b u := by
        unfold areaWindowCoeff b
        field_simp
        ring

private theorem bins_bounded (S : Multiset Box) :
    ∃ N : ℕ, ∀ r ∈ S, bin r.h < N := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons r R ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (bin r.h + 1) n, ?_⟩
    intro s hs
    rcases Multiset.mem_cons.mp hs with rfl | hs
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (hn s hs).trans_le (le_max_right _ _)

private theorem area_le_window_sum (u N : ℕ) (S : Multiset Box)
    (hS : ∀ r ∈ S, r.area ≤ ∑ d ∈ range N,
      areaWindowCoeff (u + 16 * d) * weight (u + 16 * d) r) :
    area S ≤ ∑ d ∈ range N, areaWindowCoeff (u + 16 * d) * load (u + 16 * d) S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    simp only [load_cons, mul_add, Finset.sum_add_distrib, area_cons]
    exact add_le_add (hS r (by simp)) (ih (fun s hs => hS s (Multiset.mem_cons_of_mem hs)))

/-- Equation (21) for an arbitrary finite family of remaining rows. -/
theorem free_area_bound {j : ℕ} (hj : J₀ ≤ j) {S : Multiset Box}
    (hs : ∀ r ∈ S, Row r ∧ j ≤ bin r.h) (hF : ∀ l ≥ J, load l S ≤ 0.98) :
    area S < (0.982 : ℝ) * b j := by
  let u := max j J
  have huJ : J ≤ u := le_max_right _ _
  have hu := J_pos.trans_le huJ
  obtain ⟨N, hN⟩ := bins_bounded S
  have hsum : area S ≤ ∑ d ∈ range N,
      areaWindowCoeff (u + 16 * d) * load (u + 16 * d) S := by
    apply area_le_window_sum
    intro r hrS
    obtain ⟨hr, hjr⟩ := hs r hrS
    have hlow : u ≤ bin r.h := max_le hjr hr.index
    let d := (bin r.h - u) / 16
    have hd : d ∈ range N := by
      rw [Finset.mem_range]
      have h := hN r hrS
      dsimp [d]
      omega
    have hin : bin r.h ∈ window (u + 16 * d) := by
      apply Finset.mem_Ico.mpr
      dsimp [d]
      omega
    exact (row_area_le_window (by omega) hr hin).trans
      (Finset.single_le_sum
        (f := fun e => areaWindowCoeff (u + 16 * e) * weight (u + 16 * e) r)
        (fun e _ => mul_nonneg (areaWindowCoeff_nonneg _) (weight_nonneg _ hr)) hd)
  have hU : (44981 : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast (show 44981 ≤ u from hj.trans (le_max_left j J))
  have hfrac : (48 : ℝ) / (u : ℝ) ≤ 48 / 44981 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hU
  have hnum : (0.98 : ℝ) * (1 + 48 / (u : ℝ)) < 0.982 := by linarith only [hfrac]
  calc
    area S ≤ ∑ d ∈ range N, areaWindowCoeff (u + 16 * d) * load (u + 16 * d) S := hsum
    _ ≤ ∑ d ∈ range N, areaWindowCoeff (u + 16 * d) * (0.98 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (hF _ (by omega)) (areaWindowCoeff_nonneg _)
    _ = (0.98 : ℝ) * ∑ d ∈ range N, areaWindowCoeff (u + 16 * d) := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ (0.98 : ℝ) * ((1 + 48 / (u : ℝ)) * b u) :=
      mul_le_mul_of_nonneg_left (area_window_sum_le hu N) (by norm_num)
    _ = ((0.98 : ℝ) * (1 + 48 / (u : ℝ))) * b u := by ring
    _ < (0.982 : ℝ) * b u := mul_lt_mul_of_pos_right hnum (b_pos hu)
    _ ≤ (0.982 : ℝ) * b j :=
      mul_le_mul_of_nonneg_left (b_anti (J₀_pos.trans_le hj) (le_max_left j J)) (by norm_num)

end HR
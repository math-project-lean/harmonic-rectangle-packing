import HR.Bins
import HR.Spectrum
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

namespace HR

open Finset

private theorem first_le_iff_nat {k n : ℕ} :
    first k ≤ n ↔ M ≤ n ∧ k^3 * M ≤ (n + 1) * J^3 := by
  have hD : 0 < J^3 := by decide
  unfold first
  rw [max_le_iff]
  apply and_congr Iff.rfl
  calc
    _ ↔ (k^3 * M + J^3 - 1) / J^3 < n + 2 := by omega
    _ ↔ k^3 * M + J^3 - 1 < (n + 2) * J^3 := Nat.div_lt_iff_lt_mul hD
    _ ↔ _ := by
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega

private theorem B_eq_ratio : B = (J : ℝ)^3 / (M : ℝ) := by rw [castM]; rfl

private theorem B_mul_M : B * (M : ℝ) = (J : ℝ)^3 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast M_pos
  rw [B_eq_ratio, div_mul_cancel₀ _ hM.ne']

private theorem M_le_first (k : ℕ) : M ≤ first k := le_max_left _ _

private theorem first_le_iff_scaled {k n : ℕ} :
    first k ≤ n ↔ M ≤ n ∧ (k : ℝ)^3 ≤ ((n : ℝ) + 1) * B := by
  rw [first_le_iff_nat]
  apply and_congr Iff.rfl
  have hM : 0 < (M : ℝ) := by exact_mod_cast M_pos
  rw [B_eq_ratio, ← mul_div_assoc, le_div_iff₀ hM]
  exact_mod_cast (Iff.rfl : k^3 * M ≤ (n + 1) * J^3 ↔ _)

/-- The exact first tail label, with the truncation at M. -/
theorem first_eq_ceil (k : ℕ) :
    first k = max M (⌈(k : ℝ)^3 / B⌉₊ - 1) := by
  have hiff (n : ℕ) : first k ≤ n ↔ max M (⌈(k : ℝ)^3 / B⌉₊ - 1) ≤ n := by
    rw [first_le_iff_scaled, max_le_iff]
    apply and_congr Iff.rfl
    rw [show ⌈(k : ℝ)^3 / B⌉₊ - 1 ≤ n ↔ ⌈(k : ℝ)^3 / B⌉₊ ≤ n + 1 by omega,
      Nat.ceil_le, div_le_iff₀ B_pos]
    push_cast
    rfl
  exact le_antisymm ((hiff _).2 le_rfl) ((hiff _).1 le_rfl)

theorem first_mono : Monotone first := by
  intro k l hkl
  have h := first_le_iff_scaled.mp (le_rfl : first l ≤ first l)
  exact first_le_iff_scaled.mpr ⟨h.1, (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hkl) 3).trans h.2⟩

theorem first_J : first J = M := by
  apply le_antisymm _ (M_le_first J)
  apply first_le_iff_nat.mpr
  exact ⟨le_rfl, by rw [mul_comm (J^3) M]; gcongr; omega⟩

private theorem first_le_iff_tile_height {k n : ℕ} (hk : 0 < k) :
    first k ≤ n ↔ M ≤ n ∧ (tile n).h ≤ b k := by
  rw [first_le_iff_scaled]
  apply and_congr Iff.rfl
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  change _ ↔ 1 / ((n : ℝ) + 1) ≤ B / (k : ℝ)^3
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm B]

theorem mem_labels_iff {k n : ℕ} (hk : J ≤ k) :
    n ∈ labels k ↔ M ≤ n ∧ InBin k (tile n).h := by
  simp only [labels, Finset.mem_Ico, ← not_le,
    first_le_iff_tile_height (J_pos.trans_le hk),
    first_le_iff_tile_height (Nat.succ_pos _), InBin]
  constructor
  · rintro ⟨⟨hm, hupper⟩, hlower⟩
    exact ⟨hm, (fun h => hlower ⟨hm, h⟩), hupper⟩
  · rintro ⟨hm, hlower, hupper⟩
    exact ⟨⟨hm, hupper⟩, fun h => hlower h.2⟩

theorem mem_choices_iff {j n : ℕ} (hj : J ≤ j) :
    n ∈ choices j ↔ ∃ k : ℕ, J ≤ k ∧ eligible j k ∧ n ∈ labels k := by
  have hj4 : 0 < j + 4 := by omega
  have hj20 : 0 < j + 20 := by omega
  simp only [choices, Finset.mem_Ico]
  constructor
  · intro h
    have hlo := (first_le_iff_tile_height hj4).1 h.1
    have hhi : b (j + 20) < (tile n).h :=
      lt_of_not_ge fun hh => h.2.not_ge ((first_le_iff_tile_height hj20).2 ⟨hlo.1, hh⟩)
    have hy : 0 < (tile n).h := by unfold tile; positivity
    have hyt : (tile n).h ≤ T := hlo.2.trans (by rw [← b_J]; exact b_anti J_pos (by omega))
    have hklo := le_bin hy hlo.2
    have hkhi := bin_lt hj20 hhi
    have hk : J ≤ bin (tile n).h := by omega
    exact ⟨bin (tile n).h, hk, ⟨hklo, by omega⟩, (mem_labels_iff hk).2 ⟨hlo.1, bin_spec hy hyt⟩⟩
  · rintro ⟨k, _, hk, hn⟩
    have hkn := Finset.mem_Ico.1 hn
    exact ⟨(first_mono hk.1).trans hkn.1, hkn.2.trans_le (first_mono (by
      have := hk.2
      omega))⟩

private theorem first_bounds {k : ℕ} (hk : J ≤ k) :
    (k : ℝ)^3 / B - 1 ≤ (first k : ℝ) ∧ (first k : ℝ) ≤ (k : ℝ)^3 / B := by
  constructor
  · have h := (first_le_iff_scaled.mp (le_rfl : first k ≤ first k)).2
    linarith [(div_le_iff₀ B_pos).2 h]
  · by_cases hm : first k = M
    · rw [hm, le_div_iff₀ B_pos, mul_comm _ B, B_mul_M]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 3
    · have hfirst : 0 < first k := M_pos.trans_le (M_le_first k)
      have hs : first k - 1 + 1 = first k := Nat.sub_add_cancel hfirst
      have hM : M ≤ first k - 1 := by have := M_le_first k; omega
      have hlt : (first k - 1 : ℕ) < first k := by omega
      have hscaled : ((↑(first k - 1 : ℕ) : ℝ) + 1) * B < (k : ℝ)^3 :=
        lt_of_not_ge fun hh => hlt.not_ge (first_le_iff_scaled.mpr ⟨hM, hh⟩)
      have he : (↑(first k - 1 : ℕ) : ℝ) + 1 = (first k : ℝ) := by exact_mod_cast hs
      rw [he] at hscaled
      exact ((lt_div_iff₀ B_pos).2 hscaled).le

private theorem first_interval_card_lower {u v : ℕ} (hu : J ≤ u) (huv : u ≤ v) :
    ((v : ℝ)^3 - (u : ℝ)^3) / B - 1 ≤ ((Finset.Ico (first u) (first v)).card : ℝ) := by
  rw [Nat.card_Ico, Nat.cast_sub (first_mono huv), sub_div]
  linarith [(first_bounds (hu.trans huv)).1, (first_bounds hu).2]

theorem labels_card_lower {k : ℕ} (hk : J ≤ k) : 570000 ≤ (labels k).card := by
  have hkr : (45000 : ℝ) ≤ k := by exact_mod_cast (show 45000 ≤ k from hk)
  have hsq : (45000 : ℝ)^2 ≤ (k : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hkr 2
  have hB : (570001 : ℝ) * B ≤ 3 * (45000 : ℝ)^2 + 3 * 45000 + 1 := by norm_num [B, J]
  have hnum : (570001 : ℝ) * B ≤ ((k : ℝ) + 1)^3 - (k : ℝ)^3 := by linarith only [hkr, hsq, hB]
  have hdiv := (le_div_iff₀ B_pos).2 hnum
  have h := first_interval_card_lower hk (Nat.le_succ k)
  push_cast at h
  have hcard : (570000 : ℝ) ≤ ((labels k).card : ℝ) := by
    change _ ≤ ((Finset.Ico (first k) (first (k + 1))).card : ℝ)
    linarith
  exact_mod_cast hcard

theorem choices_card_lower {j : ℕ} (hj : J ≤ j) :
    (((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) / B - 1 ≤ ((choices j).card : ℝ) := by
  have h := first_interval_card_lower (u := j + 4) (v := j + 20) (by omega : J ≤ j + 4)
    (by omega)
  simpa only [Nat.cast_add, Nat.cast_ofNat, choices] using h

theorem choices_card_width_bound {j : ℕ} (hj : J ≤ j) :
    48 * ((j : ℝ) + 1)^3 / (B * (j : ℝ)) ≤ ((choices j).card : ℝ) := by
  have hjr : (45000 : ℝ) ≤ j := by exact_mod_cast (show 45000 ≤ j from hj)
  have hp : 0 < (j : ℝ) := by linarith
  have hB : B ≤ 11000 := by norm_num [B, J]
  have hprod := mul_le_mul_of_nonneg_right hB hp.le
  have hs := mul_le_mul_of_nonneg_right (show (45000 : ℝ) ≤ j from hjr) hp.le
  apply le_trans _ (choices_card_lower hj)
  have hpoly : 48 * ((j : ℝ) + 1)^3 ≤
      ((((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) - B) * (j : ℝ) := by
    linarith only [hjr, hprod, hs]
  rw [show ((((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) / B - 1) =
      ((((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) - B) / B by
        symm
        calc
          _ = (((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) / B - B / B := sub_div _ _ _
          _ = _ := by rw [div_self B_pos.ne']]
  apply (div_le_div_iff₀ (mul_pos B_pos hp) B_pos).2
  calc
    _ = (48 * ((j : ℝ) + 1)^3) * B := by ring
    _ ≤ ((((j : ℝ) + 20)^3 - ((j : ℝ) + 4)^3) - B) * (j : ℝ) * B :=
      mul_le_mul_of_nonneg_right hpoly B_pos.le
    _ = _ := by ring

/-- The quota-to-choice ratio in (4). -/
theorem quota_div_choices_le {r : Box} (hr : Row r) :
    (quota r : ℝ) / ((choices (bin r.h)).card : ℝ) ≤ (bin r.h : ℝ) * r.w / 48 := by
  let j := bin r.h
  have hj : J ≤ j := hr.index
  have hH : b (j + 1) < r.h := hr.height.1
  have hW : 0 ≤ r.w := hr.1.le.trans hr.2.1
  have hjp : 0 < (j : ℝ) := by exact_mod_cast J_pos.trans_le hj
  have hb := b_pos (Nat.succ_pos j)
  have hN := choices_card_width_bound hj
  have hNp : 0 < ((choices j).card : ℝ) := by
    have hp : 0 < 48 * ((j : ℝ) + 1)^3 / (B * (j : ℝ)) := by
      have := B_pos
      positivity
    exact hp.trans_le hN
  apply (div_le_iff₀ hNp).2
  calc
    (quota r : ℝ) ≤ r.w / r.h := Nat.floor_le (div_nonneg hW hr.1.le)
    _ ≤ r.w / b (j + 1) := div_le_div_of_nonneg_left hW hb hH.le
    _ = ((j : ℝ) * r.w / 48) * (48 * ((j : ℝ) + 1)^3 / (B * (j : ℝ))) := by
      unfold b
      push_cast
      field_simp [B_pos.ne', hjp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

end HR


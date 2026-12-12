import HR.SpectrumLocalCounting
import Mathlib.Data.Finset.Prod

noncomputable section

namespace HR

open Finset
open scoped BigOperators

open Classical in
def rowOutputLabels (ell j : ℕ) (H : ℝ) : Finset ℕ :=
  (choices j).filter fun n => outputWindow ell (above H n).h

open Classical in
def mainOutputPairs (ell k : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico 4 20).product (labels k)).filter fun p =>
    outputWindow ell (above (b (k - p.1)) p.2).h

def rowOutputCost (ell j : ℕ) (H : ℝ) : ℝ :=
  ∑ n ∈ rowOutputLabels ell j H, (tile n).w

def mainOutputCost (ell k : ℕ) : ℝ :=
  ∑ p ∈ mainOutputPairs ell k, (tile p.2).w

open Classical in
theorem mem_rowOutputLabels {ell j n : ℕ} {H : ℝ} :
    n ∈ rowOutputLabels ell j H ↔ n ∈ choices j ∧ outputWindow ell (above H n).h :=
  Finset.mem_filter

open Classical in
theorem mem_mainOutputPairs {ell k : ℕ} {p : ℕ × ℕ} :
    p ∈ mainOutputPairs ell k ↔
      p.1 ∈ Ico 4 20 ∧ p.2 ∈ labels k ∧ outputWindow ell (above (b (k - p.1)) p.2).h := by
  rw [mainOutputPairs, Finset.mem_filter]
  have hprod : p ∈ (Ico 4 20).product (labels k) ↔ p.1 ∈ Ico 4 20 ∧ p.2 ∈ labels k :=
    Finset.mem_product
  rw [hprod, and_assoc]

private theorem tile_height_product_le_sub {n m : ℕ} (hnm : n < m) :
    (tile n).h * (tile m).h ≤ (tile n).h - (tile m).h := by
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  have hmp : 0 < (m : ℝ) + 1 := by positivity
  have hcmp : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
  unfold tile
  calc
    _ = 1 / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by rw [div_mul_div_comm, one_mul]
    _ ≤ ((m : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      field_simp [hnp.ne', hmp.ne']
      ring

/-- Distinct labels have output heights separated by the square of any common height floor. -/
theorem row_height_separation {H s : ℝ} {n m : ℕ} (hs : 0 ≤ s)
    (hn : s ≤ (tile n).h) (hm : s ≤ (tile m).h) (hne : n ≠ m) :
    s^2 ≤ |(above H n).h - (above H m).h| := by
  have habs : |(above H n).h - (above H m).h| = |(tile m).h - (tile n).h| := by
    congr 1
    change (H - (tile n).h) - (H - (tile m).h) = _
    ring
  rw [habs]
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · calc
      _ ≤ (tile n).h * (tile m).h := by rw [pow_two]; exact mul_le_mul hn hm hs (hs.trans hn)
      _ ≤ (tile n).h - (tile m).h := tile_height_product_le_sub hnm
      _ ≤ _ := by simpa only [neg_sub] using neg_le_abs ((tile m).h - (tile n).h)
  · calc
      _ ≤ (tile m).h * (tile n).h := by rw [pow_two]; exact mul_le_mul hm hn hs (hs.trans hm)
      _ ≤ (tile m).h - (tile n).h := tile_height_product_le_sub hmn
      _ ≤ _ := le_abs_self _

private theorem eligible_width_cap {j k n : ℕ} {H : ℝ} (hk : J ≤ k) (hek : eligible j k)
    (hH : InBin j H) (hw : (tile n).w < H) : (tile n).w ≤ b (k - 19) := by
  have hk' : 45000 ≤ k := hk
  have hj : k - 19 ≤ j := by have := hek.2; omega
  exact hw.le.trans (hH.2.trans (b_anti (by omega) hj))

private theorem main_setup {k d : ℕ} (hk : J ≤ k) (hd : d ∈ Ico 4 20) :
    J₀ ≤ k - d ∧ eligible (k - d) k ∧ InBin (k - d) (b (k - d)) := by
  have hK : 45000 ≤ k := hk
  have hd' := Finset.mem_Ico.1 hd
  have hj : J₀ ≤ k - d := by change 44981 ≤ k - d; omega
  exact ⟨hj, ⟨by omega, by omega⟩,
    ⟨b_strict (J₀_pos.trans_le hj) (Nat.lt_succ_self _), le_rfl⟩⟩

private theorem main_cross_height_order {k d e n m : ℕ} (hk : J ≤ k)
    (hd : d ∈ Ico 4 20) (he : e ∈ Ico 4 20) (hde : d < e)
    (hn : n ∈ labels k) (hm : m ∈ labels k) :
    (b (k + 16))^2 ≤ (above (b (k - e)) m).h - (above (b (k - d)) n).h := by
  have hK : 45000 ≤ k := hk
  have hKr : (45000 : ℝ) ≤ k := by exact_mod_cast hK
  have hkp : 0 < (k : ℝ) := by linarith
  have hd' := Finset.mem_Ico.1 hd
  have he' := Finset.mem_Ico.1 he
  have hdpos : 0 < k - d := by omega
  have hepos : 0 < k - e := by omega
  have hk4 : 4 ≤ k := by omega
  have hk4pos : 0 < ((k - 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 4 by omega)
  have hdn : ((k - d : ℕ) : ℝ) ≤ ((k - 4 : ℕ) : ℝ) := by
    exact_mod_cast (show k - d ≤ k - 4 by omega)
  have hden : 0 < ((k - d : ℕ) : ℝ) := by exact_mod_cast hdpos
  have hgap := (b_sub_bounds hepos (show k - e ≤ k - d by omega)).1
  have hsep : (1 : ℝ) ≤ ((k - d : ℕ) : ℝ) - ((k - e : ℕ) : ℝ) := by
    have h : ((k - e : ℕ) : ℝ) + 1 ≤ ((k - d : ℕ) : ℝ) := by
      exact_mod_cast (show k - e + 1 ≤ k - d by omega)
    linarith
  have h3B : 0 ≤ 3 * B := by have := B_pos; positivity
  have hBase : 3 * B / ((k - 4 : ℕ) : ℝ)^4 ≤ b (k - e) - b (k - d) := by
    calc
      _ ≤ 3 * B / ((k - d : ℕ) : ℝ)^4 :=
        div_le_div_of_nonneg_left h3B (by positivity)
          (pow_le_pow_left₀ hden.le hdn 4)
      _ ≤ 3 * B * (((k - d : ℕ) : ℝ) - ((k - e : ℕ) : ℝ)) / ((k - d : ℕ) : ℝ)^4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsep h3B
      _ ≤ _ := hgap
  have hYS : (tile m).h - (tile n).h ≤ 3 * B / (k : ℝ)^4 := by
    have hLeft := ((mem_labels_iff hk).1 hn).2.1
    have hRight := ((mem_labels_iff hk).1 hm).2.2
    have hB := (b_sub_bounds (J_pos.trans_le hk) (Nat.le_succ k)).2
    push_cast at hB
    rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, mul_one] at hB
    linarith only [hLeft, hRight, hB]
  have hDiff : ((k : ℝ) - ((k - 4 : ℕ) : ℝ)) = 4 := by rw [Nat.cast_sub hk4]; ring
  have hRecip := (inverse_pow_sub_bounds 3 hk4pos
    (show ((k - 4 : ℕ) : ℝ) ≤ k by exact_mod_cast Nat.sub_le k 4)).1
  rw [show (↑(3 : ℕ) : ℝ) + 1 = 4 by norm_num, hDiff] at hRecip
  have hMargin : 48 * B / (k : ℝ)^5 ≤
      3 * B / ((k - 4 : ℕ) : ℝ)^4 - 3 * B / (k : ℝ)^4 := by
    calc
      _ = (3 * B) * (4 * 4 / (k : ℝ)^5) := by ring
      _ ≤ (3 * B) * (1 / ((k - 4 : ℕ) : ℝ)^4 - 1 / (k : ℝ)^4) :=
        mul_le_mul_of_nonneg_left hRecip h3B
      _ = _ := by ring
  have hScale : (b (k + 16))^2 ≤ 48 * B / (k : ℝ)^5 := by
    have hB : B ≤ 11000 := by norm_num [B, J]
    have hLarge : B ≤ 48 * (k : ℝ) := by linarith only [hB, hKr]
    calc
      _ ≤ (b k)^2 := pow_le_pow_left₀ (b_pos (by omega)).le
        (b_anti (J_pos.trans_le hk) (by omega)) 2
      _ = B * B / (k : ℝ)^6 := by unfold b; field_simp [hkp.ne']
      _ ≤ B * (48 * (k : ℝ)) / (k : ℝ)^6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLarge B_pos.le) (by positivity)
      _ = _ := by field_simp [hkp.ne']
  change _ ≤ (b (k - e) - (tile m).h) - (b (k - d) - (tile n).h)
  linarith only [hScale, hMargin, hBase, hYS]

/-- All 16 main-reservoir choices at a tile index share one spacing bound. -/
theorem main_height_separation {k : ℕ} {p p' : ℕ × ℕ} (hk : J ≤ k)
    (hd : p.1 ∈ Ico 4 20) (he : p'.1 ∈ Ico 4 20)
    (hn : p.2 ∈ labels k) (hm : p'.2 ∈ labels k) (hne : p ≠ p') :
    (b (k + 16))^2 ≤
      |(above (b (k - p.1)) p.2).h - (above (b (k - p'.1)) p'.2).h| := by
  rcases lt_trichotomy p.1 p'.1 with h | h | h
  · have hAbs := neg_le_abs ((above (b (k - p.1)) p.2).h - (above (b (k - p'.1)) p'.2).h)
    rw [neg_sub] at hAbs
    exact (main_cross_height_order hk hd he h hn hm).trans hAbs
  · have hnne : p.2 ≠ p'.2 := fun heq => hne (Prod.ext h heq)
    have ht := b_anti (Nat.succ_pos k) (show k + 1 ≤ k + 16 by omega)
    rw [h]
    exact row_height_separation (b_pos (by omega)).le
      (ht.trans ((mem_labels_iff hk).1 hn).2.1.le)
      (ht.trans ((mem_labels_iff hk).1 hm).2.1.le) hnne
  · exact (main_cross_height_order hk he hd h hm hn).trans (le_abs_self _)

/-- One real row contributes from its entire choice set to each eligible charge index. -/
theorem row_output_cost_le {ell j k : ℕ} {H : ℝ} (hell : J ≤ ell) (hj : J ≤ j) (hk : J ≤ k)
    (hH : InBin j H) (hek : eligible j k) :
    rowOutputCost ell j H ≤ spectrumCostBound ell k := by
  have hj₀ : J₀ ≤ j := (by decide : J₀ ≤ J).trans hj
  have hChoice (n : ℕ) (hn : n ∈ rowOutputLabels ell j H) :
      ∃ t : ℕ, J ≤ t ∧ eligible j t ∧ n ∈ labels t :=
    (mem_choices_iff hj).1 (mem_rowOutputLabels.1 hn).1
  have hY (n : ℕ) (hn : n ∈ rowOutputLabels ell j H) : b (k + 16) ≤ (tile n).h := by
    obtain ⟨t, ht, het, hnt⟩ := hChoice n hn
    have hidx : t + 1 ≤ k + 16 := by have := het.2; have := hek.1; omega
    exact (b_anti (Nat.succ_pos t) hidx).trans ((mem_labels_iff ht).1 hnt).2.1.le
  apply spectrum_cost_of_separation (rowOutputLabels ell j H) hell hk
    (fun n => (above H n).h) (fun n => (tile n).w)
  · exact fun _ hn => (mem_rowOutputLabels.1 hn).2
  · exact fun n hn m hm hne => row_height_separation (b_pos (by omega)).le (hY n hn) (hY m hm) hne
  · intro n hn
    obtain ⟨t, ht, het, hnt⟩ := hChoice n hn
    exact eligible_width_cap hk hek hH (eligible_tile_bounds hj₀ ht hH het hnt).width_lt_height

theorem main_output_cost_le {ell k : ℕ} (hell : J ≤ ell) (hk : J ≤ k) :
    mainOutputCost ell k ≤ spectrumCostBound ell k := by
  apply spectrum_cost_of_separation (mainOutputPairs ell k) hell hk
    (fun p => (above (b (k - p.1)) p.2).h) (fun p => (tile p.2).w)
  · exact fun _ hp => (mem_mainOutputPairs.1 hp).2.2
  · intro p hp p' hp' hne
    obtain ⟨hd, hn, _⟩ := mem_mainOutputPairs.1 hp
    obtain ⟨he, hm, _⟩ := mem_mainOutputPairs.1 hp'
    exact main_height_separation hk hd he hn hm hne
  · intro p hp
    obtain ⟨hd, hn, _⟩ := mem_mainOutputPairs.1 hp
    obtain ⟨hj, hek, hH⟩ := main_setup hk hd
    exact eligible_width_cap hk hek hH (eligible_tile_bounds hj hk hH hek hn).width_lt_height

theorem row_output_spectrum_of_pos {ell j k : ℕ} {H : ℝ} (hj : J ≤ j)
    (hH : InBin j H) (hek : eligible j k) (hp : 0 < rowOutputCost ell j H) :
    Spectrum.InSpectrum ell k := by
  have hne : (rowOutputLabels ell j H).Nonempty := by
    by_contra h
    simp [rowOutputCost, Finset.not_nonempty_iff_eq_empty.mp h] at hp
  obtain ⟨n, hn⟩ := hne
  have hspec := mem_rowOutputLabels.1 hn
  obtain ⟨t, ht, het, hnt⟩ := (mem_choices_iff hj).1 hspec.1
  exact eligible_above_spectrum ((by decide : J₀ ≤ J).trans hj) ht hH hek het hnt hspec.2

theorem main_output_spectrum_of_pos {ell k : ℕ} (hk : J ≤ k)
    (hp : 0 < mainOutputCost ell k) : Spectrum.InSpectrum ell k := by
  have hne : (mainOutputPairs ell k).Nonempty := by
    by_contra h
    simp [mainOutputCost, Finset.not_nonempty_iff_eq_empty.mp h] at hp
  obtain ⟨p, hp'⟩ := hne
  obtain ⟨hd, hn, hout⟩ := mem_mainOutputPairs.1 hp'
  obtain ⟨hj, hek, hH⟩ := main_setup hk hd
  exact eligible_above_spectrum hj hk hH hek hek hn hout

end HR


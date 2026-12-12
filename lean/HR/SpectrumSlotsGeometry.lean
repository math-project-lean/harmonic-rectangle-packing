import HR.SpectrumSlots

noncomputable section

namespace HR

private theorem power_gap_succ (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((m : ℝ) + 1) * a^m * (b - a) ≤ b^(m + 1) - a^(m + 1) ∧
    b^(m + 1) - a^(m + 1) ≤ ((m : ℝ) + 1) * b^m * (b - a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd := sub_nonneg.mpr hab
    have hp := pow_le_pow_left₀ ha hab (m + 1)
    constructor
    · calc
        _ = a * (((m : ℝ) + 1) * a^m * (b - a)) + a^(m+1) * (b - a) := by
          simp only [Nat.cast_succ, pow_succ a m]
          ring
        _ ≤ a * (b^(m+1) - a^(m+1)) + b^(m+1) * (b - a) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.1 ha) (mul_le_mul_of_nonneg_right hp hd)
        _ = _ := by
          simp only [pow_succ a (m+1), pow_succ b (m+1)]
          ring
    · calc
        _ = b * (b^(m+1) - a^(m+1)) + a^(m+1) * (b - a) := by
          simp only [pow_succ a (m+1), pow_succ b (m+1)]
          ring
        _ ≤ b * (((m : ℝ) + 1) * b^m * (b - a)) + b^(m+1) * (b - a) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 (ha.trans hab))
            (mul_le_mul_of_nonneg_right hp hd)
        _ = _ := by
          simp only [Nat.cast_succ, pow_succ b m]
          ring

/-- Bounds for a reciprocal power difference by its endpoint slopes. -/
theorem inverse_pow_sub_bounds (m : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ((m : ℝ) + 1) * (v - u) / v^(m + 2) ≤ 1 / u^(m + 1) - 1 / v^(m + 1) ∧
    1 / u^(m + 1) - 1 / v^(m + 1) ≤ ((m : ℝ) + 1) * (v - u) / u^(m + 2) := by
  have hv := hu.trans_le huv
  have hd := sub_nonneg.mpr huv
  have hEq : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp [hu.ne', hv.ne']
  have hlow : (v - u) / v^2 ≤ 1 / u - 1 / v := by
    rw [hEq]
    exact div_le_div_of_nonneg_left hd (mul_pos hu hv)
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right huv hv.le)
  have hhigh : 1 / u - 1 / v ≤ (v - u) / u^2 := by
    rw [hEq]
    exact div_le_div_of_nonneg_left hd (by positivity)
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_left huv hu.le)
  have h := power_gap_succ m (show 0 ≤ 1/v by positivity) (one_div_le_one_div_of_le hu huv)
  simp only [one_div_pow] at h
  have hf (s : ℝ) (hs : 0 < s) :
      ((m : ℝ) + 1) * (1 / s^m) * ((v - u) / s^2) =
        ((m : ℝ) + 1) * (v - u) / s^(m + 2) := by
    rw [pow_add]
    field_simp [hs.ne']
  constructor
  · rw [← hf v hv]
    exact (mul_le_mul_of_nonneg_left hlow (by positivity)).trans h.1
  · rw [← hf u hu]
    exact h.2.trans (mul_le_mul_of_nonneg_left hhigh (by positivity))

theorem b_sub_bounds {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    3 * B * ((j : ℝ) - (i : ℝ)) / (j : ℝ)^4 ≤ b i - b j ∧
    b i - b j ≤ 3 * B * ((j : ℝ) - (i : ℝ)) / (i : ℝ)^4 := by
  have h := inverse_pow_sub_bounds 2 (show 0 < (i : ℝ) by exact_mod_cast hi)
    (show (i : ℝ) ≤ j by exact_mod_cast hij)
  rw [show (↑(2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
  constructor
  · calc
      _ = B * (3 * ((j : ℝ) - (i : ℝ)) / (j : ℝ)^4) := by ring
      _ ≤ B * (1 / (i : ℝ)^3 - 1 / (j : ℝ)^3) :=
        mul_le_mul_of_nonneg_left h.1 B_pos.le
      _ = _ := by unfold b; ring
  · calc
      _ = B * (1 / (i : ℝ)^3 - 1 / (j : ℝ)^3) := by unfold b; ring
      _ ≤ B * (3 * ((j : ℝ) - (i : ℝ)) / (i : ℝ)^4) :=
        mul_le_mul_of_nonneg_left h.2 B_pos.le
      _ = _ := by ring

structure EligibleTileBounds (j : ℕ) (H : ℝ) (n : ℕ) : Prop where
  width_pos : 0 < (tile n).w
  width_lt_height : (tile n).w < H
  gap_pos : 0 < (above H n).h
  gap_lt_width : (above H n).h < (tile n).w
  ratio_le : (above H n).h / H ≤ 60 / (j : ℝ)
  ratio_cutoff : 60 / (j : ℝ) < 0.00135
  gap_lower : 9 * B / ((j : ℝ) + 4)^4 ≤ (above H n).h
  gap_upper : (above H n).h ≤ 60 * B / (j : ℝ)^4
  gap_lt_initial : (above H n).h < 60.11 * T / (J : ℝ)
  gap_cube : (above H n).h^3 * (n : ℝ)^4 ≤ (0.00134 : ℝ)^3 * (M : ℝ)
  gap_le_T : (above H n).h ≤ 0.00134 * T

theorem eligible_tile_bounds {j k n : ℕ} {H : ℝ} (hj : J₀ ≤ j) (hk : J ≤ k)
    (hH : InBin j H) (hek : eligible j k) (hn : n ∈ labels k) :
    EligibleTileBounds j H n := by
  have hjn : 0 < j := J₀_pos.trans_le hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast hjn
  have hjr : (44981 : ℝ) ≤ j := by exact_mod_cast (show 44981 ≤ j from hj)
  have hj4 : 0 < j + 4 := by omega
  have ⟨hnM, hy⟩ := (mem_labels_iff hk).1 hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast M_pos.trans_le hnM
  have hyLo : b (j + 20) < (tile n).h :=
    (b_anti (Nat.succ_pos k) (by have := hek.2; omega)).trans_lt hy.1
  have hyHi : (tile n).h ≤ b (j + 4) := hy.2.trans (b_anti hj4 hek.1)
  have hHp : 0 < H := (b_pos (Nat.succ_pos j)).trans hH.1
  let g : ℝ := (above H n).h
  have hg : g = H - (tile n).h := rfl
  have hWidthPos : 0 < (tile n).w := by unfold tile; positivity
  have hWidthLt : (tile n).w < H := by
    apply lt_trans _ hH.1
    change 1 / (n : ℝ) < B / ((↑(j + 1 : ℕ) : ℝ))^3
    apply (div_lt_div_iff₀ hnp (by positivity)).2
    push_cast
    have hNum : ((j : ℝ) + 4)^3 ≤ B * ((n : ℝ) + 1) := by
      have h : 1 / ((n : ℝ) + 1) ≤ B / ((j : ℝ) + 4)^3 := by
        simpa [tile, b] using hyHi
      simpa only [one_mul] using (div_le_div_iff₀ (by positivity) (by positivity)).1 h
    have hB : B ≤ 11000 := by norm_num [B, J]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 44981) hjr 2
    linarith only [hNum, hB, hsq, hjr]
  have hLo : 9 * B / ((j : ℝ) + 4)^4 ≤ g := by
    have hLower := (b_sub_bounds (Nat.succ_pos j) (show j + 1 ≤ j + 4 by omega)).1
    push_cast at hLower
    have hEq : 3 * B * (((j : ℝ) + 4) - ((j : ℝ) + 1)) / ((j : ℝ) + 4)^4 =
        9 * B / ((j : ℝ) + 4)^4 := by ring
    rw [hEq] at hLower
    linarith only [hLower, hH.1, hyHi, hg]
  have hGapHi : b j - b (j + 20) ≤ 60 * B / (j : ℝ)^4 := by
    have h := (b_sub_bounds hjn (show j ≤ j + 20 by omega)).2
    push_cast at h
    rw [show ((j : ℝ) + 20) - (j : ℝ) = 20 by ring, show 3 * B * 20 = 60 * B by ring] at h
    exact h
  have hHi : g ≤ 60 * B / (j : ℝ)^4 := by
    linarith only [hGapHi, hH.2, hyLo, hg]
  have hGp : 0 < g := (by have := B_pos; positivity : 0 < 9 * B / ((j : ℝ) + 4)^4).trans_le hLo
  have hRatio : g / H ≤ 60 / (j : ℝ) := by
    have hyRatio : b (j + 20) / b j ≤ (tile n).h / H := by
      calc
        _ ≤ b (j + 20) / H :=
          div_le_div_of_nonneg_left (b_pos (by omega : 0 < j + 20)).le hHp hH.2
        _ ≤ _ := div_le_div_of_nonneg_right hyLo.le hHp.le
    have hNorm : (60 * B / (j : ℝ)^4) / b j = 60 / (j : ℝ) := by
      unfold b
      field_simp [B_pos.ne', hjp.ne']
    have hby := div_le_div_of_nonneg_right hGapHi (b_pos hjn).le
    rw [hNorm, sub_div, div_self (b_pos hjn).ne'] at hby
    rw [hg, sub_div, div_self hHp.ne']
    linarith only [hby, hyRatio]
  have hRatioCut : 60 / (j : ℝ) < 0.00135 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hjr).trans_lt (by norm_num)
  have hgSmall : g < 0.00135 * H := (div_lt_iff₀ hHp).1 (hRatio.trans_lt hRatioCut)
  have hGapWidth : g < (tile n).w := by
    have hyw : (tile n).h ≤ (tile n).w := by
      unfold tile
      exact div_le_div_of_nonneg_left (by norm_num) hnp (by linarith)
    linarith only [hg, hgSmall, hHp, hyw]
  have hTop : g < 60.11 * T / (J : ℝ) := by
    calc
      _ ≤ 60 * B / (j : ℝ)^4 := hHi
      _ ≤ 60 * B / (44981 : ℝ)^4 :=
        div_le_div_of_nonneg_left (by have := B_pos; positivity) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hjr 4)
      _ < _ := by norm_num [B, T, J]
  have hN : (n : ℝ) ≤ ((j : ℝ) + 20)^3 / B := by
    have h : B / ((j : ℝ) + 20)^3 < 1 / ((n : ℝ) + 1) := by
      simpa [tile, b] using hyLo
    have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).1 h
    apply (le_div_iff₀ B_pos).2
    linarith only [h', B_pos]
  have hCube : g^3 * (n : ℝ)^4 ≤ (0.00134 : ℝ)^3 * (M : ℝ) := by
    have hlinear : ((j : ℝ) + 20) / (j : ℝ) ≤ 1 + 20/44981 := by
      apply (div_le_iff₀ hjp).2
      linarith
    calc
      _ ≤ (60 * B / (j : ℝ)^4)^3 * (((j : ℝ) + 20)^3 / B)^4 :=
        mul_le_mul (pow_le_pow_left₀ hGp.le hHi 3) (pow_le_pow_left₀ hnp.le hN 4)
          (by positivity) (by have := B_pos; positivity)
      _ = (60^3 / B) * (((j : ℝ) + 20) / (j : ℝ))^12 := by
        field_simp [B_pos.ne', hjp.ne']
      _ ≤ (60^3 / B) * (1 + 20/44981)^12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlinear 12)
          (by have := B_pos; positivity)
      _ ≤ _ := by norm_num [B, J, castM]
  exact ⟨hWidthPos, hWidthLt, hGp, hGapWidth, hRatio, hRatioCut, hLo, hHi, hTop, hCube,
    hTop.le.trans (by norm_num [T, J])⟩

/-- An output from one eligible tile is charged to every eligible index of its row. -/
theorem eligible_above_spectrum {j k t n ell : ℕ} {H : ℝ}
    (hj : J₀ ≤ j) (ht : J ≤ t) (hH : InBin j H)
    (hk : eligible j k) (het : eligible j t) (hn : n ∈ labels t)
    (hout : x ell < (above H n).h ∧ (above H n).h ≤ z ell) :
    Spectrum.InSpectrum ell k := by
  have hgeo := eligible_tile_bounds hj ht hH het hn
  have hjr : (44981 : ℝ) ≤ j := by exact_mod_cast (show 44981 ≤ j from hj)
  have hjp : 0 < (j : ℝ) := by linarith
  have hklo : (j : ℝ) + 4 ≤ k := by exact_mod_cast hk.1
  have hkhi : (k : ℝ) ≤ (j : ℝ) + 19 := by exact_mod_cast hk.2
  have hkLinear : (k : ℝ) ≤ (1 + 19 / 44981) * (j : ℝ) := by linarith
  have hkPower := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ)) hkLinear 4
  change 9 * B ≤ z ell * (k : ℝ)^4 ∧ x ell * (k : ℝ)^4 ≤ 60.11 * B
  constructor
  · calc
      _ ≤ (above H n).h * ((j : ℝ) + 4)^4 :=
        (div_le_iff₀ (by positivity)).1 hgeo.gap_lower
      _ ≤ (above H n).h * (k : ℝ)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hklo 4) hgeo.gap_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hout.2 (by positivity)
  · calc
      _ ≤ (above H n).h * (k : ℝ)^4 :=
        mul_le_mul_of_nonneg_right hout.1.le (by positivity)
      _ ≤ (above H n).h * ((1 + 19 / 44981) * (j : ℝ))^4 :=
        mul_le_mul_of_nonneg_left hkPower hgeo.gap_pos.le
      _ = (1 + 19 / 44981)^4 * ((above H n).h * (j : ℝ)^4) := by ring
      _ ≤ (1 + 19 / 44981)^4 * (60 * B) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1 hgeo.gap_upper) (by norm_num)
      _ ≤ 60.11 * B := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) B_pos.le

end HR


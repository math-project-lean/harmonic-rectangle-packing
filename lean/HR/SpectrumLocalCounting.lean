import HR.SpectrumSlotsGeometry

noncomputable section

namespace HR

open Finset
open scoped BigOperators

def outputWindow (ell : ℕ) (g : ℝ) : Prop := x ell < g ∧ g ≤ z ell

theorem outputWindow_iff_bin_mem {ell : ℕ} {g : ℝ} (hell : J ≤ ell)
    (hg : 0 < g) (ht : g ≤ T) : outputWindow ell g ↔ bin g ∈ window ell := by
  rw [window, Finset.mem_Ico]
  constructor
  · intro h
    exact ⟨le_bin hg h.2, bin_lt (by omega : 0 < ell + 16) h.1⟩
  · intro h
    have hbin := bin_spec hg ht
    exact ⟨(b_anti (Nat.succ_pos (bin g)) (by have := h.2; omega)).trans_lt hbin.1,
      hbin.2.trans (b_anti (J_pos.trans_le hell) h.1)⟩

def spectrumCostBound (ell k : ℕ) : ℝ :=
  1.004 * (z ell - x ell) / b k + 1.002 * b k

private theorem separated_span {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s ≤ |f a - f b|)
    {x z : ℝ} (hxz : x ≤ z) (hwin : ∀ a ∈ S, x ≤ f a ∧ f a ≤ z) :
    ((S.card : ℝ) - 1) * s ≤ z - x := by
  classical
  refine Finset.strongInductionOn
    (p := fun D => (∀ a ∈ D, ∀ b ∈ D, a ≠ b → s ≤ |f a - f b|) →
      ∀ x : ℝ, x ≤ z → (∀ a ∈ D, x ≤ f a ∧ f a ≤ z) →
      ((D.card : ℝ) - 1) * s ≤ z - x) S ?_ hsep x hxz hwin
  intro D ih hSep lo hLo hWin
  by_cases hne : D.Nonempty
  · have hne' : (D.image f).Nonempty := hne.image f
    obtain ⟨m, hm, hf⟩ := Finset.mem_image.1 (Finset.min'_mem (D.image f) hne')
    have hmin (a : α) (ha : a ∈ D) : f m ≤ f a := by
      rw [hf]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem f ha)
    have htail (a : α) (ha : a ∈ D.erase m) : f m + s ≤ f a := by
      have haD := Finset.mem_of_mem_erase ha
      have h := hSep a haD m hm (Finset.ne_of_mem_erase ha)
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin a haD))] at h
      linarith
    have hcard : ((D.erase m).card : ℝ) + 1 = (D.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hm
    by_cases hneTail : (D.erase m).Nonempty
    · obtain ⟨a, ha⟩ := hneTail
      have hLo' : f m + s ≤ z := (htail a ha).trans (hWin a (Finset.mem_of_mem_erase ha)).2
      have h' := ih (D.erase m) (Finset.erase_ssubset hm)
        (fun i hi j hj e => hSep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) e)
        (f m + s) hLo' (fun i hi => ⟨htail i hi, (hWin i (Finset.mem_of_mem_erase hi)).2⟩)
      rw [← hcard]
      linarith only [h', (hWin m hm).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneTail, Finset.card_empty, Nat.cast_zero] at hcard
      rw [← hcard]
      linarith only [hLo]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith only [hLo, hs]

private theorem spectrum_cost_numeric {k ell : ℕ} (hk : J ≤ k) (hell : J ≤ ell) :
    b (k - 19) * ((z ell - x ell) / (b (k + 16))^2 + 1) ≤ spectrumCostBound ell k := by
  have hK : (45000 : ℝ) ≤ k := by exact_mod_cast (show 45000 ≤ k from hk)
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk19 : 19 ≤ k := by have : 45000 ≤ k := hk; omega
  have hBpos := b_pos (J_pos.trans_le hk)
  let c : ℝ := 1 / (1 - 19 / 45000)^3
  let d : ℝ := (1 + 16 / 45000)^6
  let δ : ℝ := z ell - x ell
  have hδ : 0 ≤ δ := sub_nonneg.mpr (b_anti (J_pos.trans_le hell) (by omega : ell ≤ ell + 16))
  have hm : (1 - 19 / 45000) * (k : ℝ) ≤ ((k - 19 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk19]
    linarith
  have hp : ((k + 16 : ℕ) : ℝ) ≤ (1 + 16 / 45000) * (k : ℝ) := by
    push_cast
    linarith
  have hm0 : 0 < (1 - 19 / 45000) * (k : ℝ) :=
    mul_pos (by norm_num) hkpos
  have hLeft : b (k - 19) ≤ c * b k := by
    unfold b
    calc
      _ ≤ B / ((1 - 19 / 45000) * (k : ℝ))^3 :=
        div_le_div_of_nonneg_left B_pos.le (by positivity) (pow_le_pow_left₀ hm0.le hm 3)
      _ = _ := by
        dsimp [c]
        rw [mul_pow, div_mul_div_comm, one_mul]
  have hInv (i : ℕ) (hi : 0 < (i : ℝ)) : 1 / (b i)^2 = (i : ℝ)^6 / B^2 := by
    unfold b
    field_simp [hi.ne', B_pos.ne']
  have hRight : 1 / (b (k + 16))^2 ≤ d / (b k)^2 := by
    rw [hInv _ (by positivity), div_eq_mul_one_div d, hInv _ hkpos, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hp 6).trans_eq (by rw [mul_pow])
  unfold spectrumCostBound
  change b (k - 19) * (δ / (b (k + 16))^2 + 1) ≤ _
  calc
    _ = b (k - 19) * (δ * (1 / (b (k + 16))^2)) + b (k - 19) := by ring
    _ ≤ (c * b k) * (δ * (d / (b k)^2)) + c * b k := by
      have hC : 0 ≤ c := by norm_num [c]
      exact add_le_add
        (mul_le_mul hLeft (mul_le_mul_of_nonneg_left hRight hδ) (by positivity)
          (mul_nonneg hC hBpos.le)) hLeft
    _ = (c * d) * δ / b k + c * b k := by field_simp [hBpos.ne']
    _ ≤ _ :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num [c, d]) hδ) hBpos.le)
        (mul_le_mul_of_nonneg_right (by norm_num [c]) hBpos.le)

/-- A separated set of actual outputs has the unscaled charge bound of (8). -/
theorem spectrum_cost_of_separation {α : Type*} [DecidableEq α] (S : Finset α)
    {ell k : ℕ} (hell : J ≤ ell) (hk : J ≤ k) (f w : α → ℝ)
    (hwin : ∀ a ∈ S, outputWindow ell (f a))
    (hsep : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → (b (k + 16))^2 ≤ |f a - f a'|)
    (hwidth : ∀ a ∈ S, w a ≤ b (k - 19)) :
    ∑ a ∈ S, w a ≤ spectrumCostBound ell k := by
  have hK : 45000 ≤ k := hk
  have hs : 0 < (b (k + 16))^2 := pow_pos (b_pos (by omega)) 2
  have hb := b_pos (show 0 < k - 19 by omega)
  have hxz : x ell ≤ z ell := b_anti (J_pos.trans_le hell) (by omega : ell ≤ ell + 16)
  have hspan := separated_span S f hs hsep hxz (fun a ha => ⟨(hwin a ha).1.le, (hwin a ha).2⟩)
  have hN : (S.card : ℝ) ≤ (z ell - x ell) / (b (k + 16))^2 + 1 := by
    linarith only [(le_div_iff₀ hs).2 hspan]
  calc
    _ ≤ ∑ _a ∈ S, b (k - 19) := Finset.sum_le_sum hwidth
    _ = (S.card : ℝ) * b (k - 19) := by simp
    _ ≤ _ := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hN hb.le).trans (spectrum_cost_numeric hk hell)

end HR


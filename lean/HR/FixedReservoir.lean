import HR.Fixed
import HR.Store
import HR.Seed

noncomputable section
namespace HR.Fixed

theorem reservoirTest_sound {u : Rect} {p : Box} (hu : u.Holds p)
    (h : reservoirTest u = true) : ReservoirInput p.swap := by
  unfold reservoirTest at h
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true h
  have hpw := Side.nonneg_of_holds hu.1
  have hph := Side.nonneg_of_holds hu.2
  have q := Q_real_pos
  have qsq := pow_pos q 2
  have hsq := Real.sq_sqrt T_pos.le
  have hp : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have h₁ : 4*(Q:ℝ)^2 ≤ 25*(u.h.lo:ℝ)^2*(2:ℝ)^33 := by exact_mod_cast h1
  have h₂ : (u.w.hi:ℝ)^2*(2:ℝ)^33 ≤ 4*(Q:ℝ)^2 := by exact_mod_cast h2
  have h₃ : 20*(u.h.hi:ℝ)*(u.w.hi:ℝ)*(2:ℝ)^33 ≤ 11*(Q:ℝ)^2 := by exact_mod_cast h3
  refine ⟨?_, Side.le_of_holds hu.2 hu.1 h0,?_,?_⟩
  · change 0.4 * Real.sqrt T ≤ p.h
    have hv : 4 * T * (Q:ℝ)^2 ≤ 25 * ((Q:ℝ) * p.h)^2 := by
      have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) hu.2.1 2
      unfold T
      norm_num at h₁ ⊢
      linarith
    apply le_of_sq_le_sq _ hph
    rw [mul_pow,hsq]
    apply le_of_mul_le_mul_left _ qsq
    linarith
  · change p.w ≤ 2*Real.sqrt T
    have hv : ((Q:ℝ)*p.w)^2 ≤ 4*(Q:ℝ)^2*T := by
      have h' := pow_le_pow_left₀ (mul_nonneg q.le hpw) hu.1.2 2
      unfold T
      norm_num at h₂ ⊢
      linarith
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hp)
    rw [mul_pow,hsq]
    apply le_of_mul_le_mul_left _ qsq
    linarith
  · change p.h * p.w ≤ 0.55*T
    apply le_of_mul_le_mul_left _ qsq
    have h' := mul_le_mul hu.2.2 hu.1.2 (mul_nonneg q.le hpw) (Nat.cast_nonneg _)
    unfold T
    norm_num at h₃ ⊢
    linarith

end HR.Fixed

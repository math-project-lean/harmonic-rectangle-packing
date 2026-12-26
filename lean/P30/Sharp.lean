import P30.Moment

/-! Only the three integer witnesses A, C and D are needed. None of the
divisions used to find them are evaluated during checking. -/
noncomputable section
namespace P30
open HR HR.Fixed

structure MomentCheck (a d m b A C D : ℕ) : Prop where
  start : 0<a
  count : 0<m
  last : b = a + (m-1)*d
  quotientLo : A*(a+b) ≤ 2*Q*m
  quotientHi : 2*Q*m ≤ (A+1)*(a+b)
  correctionLo : C*(3*(a+b)^2) ≤ A*(d^2*(m^2-1))
  correctionHi : (A+1)*(d^2*(m^2-1)) ≤ D*(12*a*b)

def momentSide (A C D : ℕ) : Side := ⟨A+C,A+1+D⟩

private theorem lower_algebra {A C a s k : ℝ} (hp : 0<s) (hn : 0 ≤ k) (hq : A*s ≤ a)
    (h : C*(3*s^2) ≤ A*k) : A+C ≤ a/s * (1+k/(3*s^2)) := by
  calc
    _ ≤ A + A*k/(3*s^2) := add_le_add_right ((le_div_iff₀ (by positivity)).mpr h) _
    _ = A * (1+k/(3*s^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr hq) (by positivity)

private theorem upper_algebra {A D a s k m : ℝ} (hp : 0<s) (hm : 0<m) (hn : 0 ≤ k)
    (hq : a ≤ A*s) (h : A*k ≤ D*m) : a/s * (1+k/m) ≤ A+D := by
  calc
    _ ≤ A * (1+k/m) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hq) (by positivity)
    _ = A + A*k/m := by ring
    _ ≤ _ := add_le_add_right ((div_le_iff₀ hm).mpr h) _

theorem MomentCheck.holds {a d m b A C D : ℕ} (h : MomentCheck a d m b A C D) :
    (momentSide A C D).Holds (series a d m) := by
  let S := (a:ℝ)+b
  let k := (d:ℝ)^2*((m:ℝ)^2-1)
  have hp : (0:ℝ)<a := by exact_mod_cast h.start
  have hb : (0:ℝ)<b := by
    have := h.last
    exact_mod_cast (show 0<b by have := h.start; omega)
  have hs : 0<S := add_pos hp hb
  have hm : 1 ≤ m^2 := one_le_pow₀ h.count
  have ke : k = ((d^2*(m^2-1):ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub hm];simp [k]
  have hk : 0≤k := ke.symm ▸ Nat.cast_nonneg _
  obtain ⟨hl,hu⟩ := series_correct h.start h.count h.last
  have hd : (Q:ℝ)*(2*m/((a:ℝ)+b)) = (2*Q*(m:ℝ))/S := by dsimp [S];ring
  have hL := mul_le_mul_of_nonneg_left hl Q_real_pos.le
  have hU := mul_le_mul_of_nonneg_left hu Q_real_pos.le
  rw [←mul_assoc,hd] at hL
  rw [←mul_assoc,hd] at hU
  simp only [momentSide,Side.Holds,Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_trans _ hL
    apply lower_algebra hs hk
    · dsimp [S];exact_mod_cast h.quotientLo
    · rw [ke];dsimp [S];exact_mod_cast h.correctionLo
  · apply hU.trans
    apply upper_algebra hs (by positivity) hk
    · dsimp [S];exact_mod_cast h.quotientHi
    · rw [ke];exact_mod_cast h.correctionHi

#print axioms MomentCheck.holds
end P30

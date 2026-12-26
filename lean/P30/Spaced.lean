import P30.Band
import Mathlib.Data.Finset.Max

/-! Charge any subset of a family that falls into a height window. The
constant term counts the first member, and the linear term bounds all
further members by spacing. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def Envelope (m : ℕ) (g : ℕ → HR.Box) (unit slope : ℕ) : Prop :=
  ∀ (I : Finset ℕ), I ⊆ range m → ∀ x z : ℝ, x ≤ z →
  (∀ i ∈ I, x ≤ Q*(g i).h ∧ Q*(g i).h ≤ z) →
  (∑ i ∈ I, Q*(g i).w) ≤ (unit:ℝ) + slope*(z-x)

variable {m w lo hi u c a e r i j : ℕ} {g : ℕ → HR.Box}

theorem Within.constant (p : Within g m w lo hi) (hu : m*w ≤ u) : Envelope m g u c := by
  intro I hI x z hx _
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx)))
  have h := sum_le_sum (s:=I) (fun i hi => p.width i (mem_range.mp (hI hi)))
  rw [sum_const,nsmul_eq_mul] at h
  apply h.trans
  have ht := card_le_card hI
  rw [card_range] at ht
  exact_mod_cast (Nat.mul_le_mul_right w ht).trans hu

/-- Units of the separation estimate are the original, unscaled lengths. -/
structure Spaced (m : ℕ) (g : ℕ → HR.Box) (a e r : ℕ) : Prop where
  first : 0 < a
  stride : 0 < r
  widths : ∀ i < m, (a:ℝ) * (g i).w ≤ 1
  gap : ∀ i j, i < j → j < m →
    ((j:ℝ)-i)*r^2 ≤ ((e:ℝ)^2)*((g j).h - (g i).h)

theorem Spaced.control (p : Spaced m g a e r) (hc : e^2 ≤ c*a*r^2) {x z : ℝ} (hx : x ≤ z)
    (hij : i ≤ j) (hj : j < m) (hlo : x ≤ Q * (g i).h) (hhi : Q * (g j).h ≤ z) :
    ((j:ℝ)-i)*Q ≤ c*(z-x)*a := by
  have hr : (0:ℝ) < r := by exact_mod_cast p.stride
  have he : ((e:ℝ)^2) ≤ c*a*(r:ℝ)^2 := by exact_mod_cast hc
  have hp : ((j:ℝ)-i)*r^2 ≤ ((e:ℝ)^2)*((g j).h - (g i).h) := by
    rcases hij.eq_or_lt with h|h
    · simp [h]
    · exact p.gap i j h hj
  have h := mul_le_mul_of_nonneg_left hp Q_real_pos.le
  rw [mul_left_comm (Q:ℝ) ((e:ℝ)^2),mul_sub] at h
  have v := h.trans (mul_le_mul_of_nonneg_left (sub_le_sub hhi hlo) (sq_nonneg _))
  have u := v.trans (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hx))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [u]

theorem Spaced.envelope (p : Spaced m g a e r) (hw : Q ≤ w*a) (hc : e^2 ≤ c*a*r^2) :
    Envelope m g w c := by
  intro I hI x z hx h
  rcases I.eq_empty_or_nonempty with h0 | H
  · rw [h0,sum_empty]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx))
  let i := I.min' H
  let j := I.max' H
  have hi : i ∈ I := I.min'_mem H
  have hj : j ∈ I := I.max'_mem H
  have hij : i ≤ j := I.min'_le j hj
  have he := p.control hc hx hij (mem_range.mp (hI hj)) (h i hi).1 (h j hj).2
  have hcard : (I.card:ℝ) ≤ (j:ℝ)-i+1 := by
    have hle : I ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨I.min'_le k hk,I.le_max' k hk⟩
    have hk := card_le_card hle
    rw [Nat.card_Icc] at hk
    rw [show (j:ℝ)-i+1 = ((j+1-i:ℕ):ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast;ring]
    exact_mod_cast hk
  have ha : (0:ℝ)<a := by exact_mod_cast p.first
  apply le_of_mul_le_mul_left _ ha
  rw [mul_sum]
  have hsum : (∑ k ∈ I, (a:ℝ)*(Q*(g k).w)) ≤ ∑ _k ∈ I, (Q:ℝ) := by
    apply sum_le_sum
    intro k hk
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (p.widths k (mem_range.mp (hI hk))) Q_real_pos.le).trans_eq
      (mul_one _)
  rw [sum_const,nsmul_eq_mul] at hsum
  have hw' : (Q:ℝ) ≤ w*(a:ℝ) := by exact_mod_cast hw
  linarith only [hsum,mul_le_mul_of_nonneg_right hcard Q_real_pos.le,he,hw']

def rowTop (a : ℕ) (h : ℝ) (i : ℕ) : HR.Box := ⟨1/((a:ℝ)+i), h-1/((a:ℝ)+i+1)⟩

theorem row_spaced (ha : 0 < a) (m : ℕ) (h : ℝ) : Spaced m (rowTop a h) a (a+m) 1 := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  refine ⟨ha,by decide,?_,?_⟩
  · intro i _
    simp only [rowTop, ←mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro i j hij hj
    let u := (a:ℝ)+i+1
    let v := (a:ℝ)+j+1
    have pu : 0 < u := by unfold u;positivity
    have pv : 0 < v := by unfold v;positivity
    have hh : u*v ≤ (((a+m:ℕ):ℝ)^2) := by
      rw [pow_two]
      have h1 : u ≤ ((a+m:ℕ):ℝ) := by unfold u;exact_mod_cast (show a+i+1 ≤ a+m by omega)
      have h2 : v ≤ ((a+m:ℕ):ℝ) := by unfold v;exact_mod_cast (show a+j+1 ≤ a+m by omega)
      exact mul_le_mul h1 h2 pv.le (by positivity)
    change ((j:ℝ)-i)*(1:ℕ)^2 ≤ (((a+m:ℕ):ℝ)^2)*((h-1/v)-(h-1/u))
    rw [Nat.cast_one,one_pow,mul_one,show h-1/v-(h-1/u) = ((j:ℝ)-i)/(u*v) by
      have h0 : (j:ℝ)-i = v-u := by unfold v u;ring
      rw [h0];field_simp;ring]
    have hn : 0 ≤ ((j:ℝ)-i)/(u*v) := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le))
      (by positivity)
    exact (mul_div_cancel₀ _ (mul_pos pu pv).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right hh hn)
end P30

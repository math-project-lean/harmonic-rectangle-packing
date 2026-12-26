import P30.Secant
import HR.Fixed

/-! Sharp bounds for an arithmetic progression of denominators.
The error after the quadratic correction is of fifth order in relative
length. All the comparisons in the certificate use integers. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def series (a d m : ℕ) : ℝ :=
  ∑ i ∈ range m, (1:ℝ) / ((a:ℝ)+(i:ℝ)*d)

theorem series_one (a m : ℕ) : series a 1 m = harmonic a m := by
  simp [series,harmonic_eq]

private theorem reflected (a d m : ℕ) :
    series a d m = ∑ i ∈ range m, (1:ℝ) / ((a:ℝ)+(m-1-i:ℕ)*d) := by
  unfold series
  apply sum_bij' (fun i _ => m-1-i) (fun i _ => m-1-i)
  · intro i hi; rw [mem_range] at *; omega
  · intro i hi; rw [mem_range] at *; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi
    rw [show m-1-(m-1-i) = i by omega]

private theorem square_sum (m : ℕ) (d : ℝ) :
    (∑ i ∈ range m, ((2*(i:ℝ)+1-m)*d)^2) = (m:ℝ)*((m:ℝ)^2-1)*d^2/3 := by
  have h₁ : (∑ i ∈ range m, (i:ℝ)) = m*((m:ℝ)-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast;ring
  have h₂ : (∑ i ∈ range m, (i:ℝ)^2) = m*((m:ℝ)-1)*(2*m-1)/6 := by
    clear h₁
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast;ring
  have e (i : ℕ) : ((2*(i:ℝ)+1-m)*d)^2 =
      4*d^2*(i:ℝ)^2 + (4*(1-m)*d^2)*i + (1-(m:ℝ))^2*d^2 := by ring
  simp only [e,sum_add_distrib,←mul_sum,h₁,h₂,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem pair_correct {a b d u v x : ℝ} (ha : 0<a) (hb : 0<b)
    (hu : a≤u) (hv : a≤v) (hd : a+b=d) (he : u+v=d) (hx : u-v=x) :
    4/d + 4*x^2/(d*d^2) ≤ 1/u + 1/v ∧
    1/u + 1/v ≤ 4/d + 4*x^2/(d*(4*a*b)) := by
  have up := ha.trans_le hu
  have vp := ha.trans_le hv
  have dp : 0<d := he ▸ add_pos up vp
  have uv : a*b ≤ u*v := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
      congrArg (a*·) (hd.trans he.symm)]
  have dd : 4*u*v ≤ d^2 := by rw [←he]; nlinarith only [sq_nonneg (u-v)]
  have h : 1/u+1/v = 4/d + 4*x^2/(d*(4*u*v)) := by
    rw [←he,←hx];field_simp;ring
  rw [h]
  constructor
  · exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left dd dp.le)) _
  · apply add_le_add_right
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ dp.le
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left uv (by norm_num)

theorem series_correct {a d m b : ℕ} (ha : 0<a) (hm : 0<m) (hb : b = a+(m-1)*d) :
    let S := (a:ℝ)+b
    let U := (d:ℝ)^2*((m:ℝ)^2-1)
    (2*m/S)*(1+U/(3*S^2)) ≤ series a d m ∧
    series a d m ≤ (2*m/S)*(1+U/(12*a*b)) := by
  intro S U
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have sp : 0<S := add_pos ap bp
  let F := fun i : ℕ => (1:ℝ)/((a:ℝ)+i*d) + 1/((a:ℝ)+(m-1-i:ℕ)*d)
  let G := fun (k : ℝ) (i : ℕ) => 4/S + 4*((2*(i:ℝ)+1-m)*d)^2/(S*k)
  have pair (i : ℕ) (hi : i∈range m) : G (S^2) i ≤ F i ∧ F i ≤ G (4*a*b) i := by
    rw [mem_range] at hi
    apply pair_correct ap bp (by simp; positivity) (by simp; positivity) rfl
    · rw [hb,Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_add,Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ m)];push_cast
      ring
    · rw [Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
  have hf : (∑ i ∈ range m, F i) = series a d m + series a d m := by
    unfold F
    rw [sum_add_distrib, ←reflected];rfl
  have hg (k : ℝ) :
      (∑ i ∈ range m, G k i) = 2*((2*m/S)*(1+U/(3*k))) := by
    simp only [G,U,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      ←sum_div,←mul_sum,square_sum]
    ring
  have h1 := sum_le_sum (s:=range m) (fun i hi => (pair i hi).1)
  have h2 := sum_le_sum (s:=range m) (fun i hi => (pair i hi).2)
  rw [hf,hg] at h1
  rw [hf,hg,show 3*(4*(a:ℝ)*b) = 12*a*b by ring] at h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

end P30

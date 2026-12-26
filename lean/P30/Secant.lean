import HR.Partition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A consecutive shelf is bounded by its endpoint secant and its midpoint
tangent. Both estimates apply even to singleton shelves. -/
noncomputable section
namespace P30
open HR Finset

def pieces (a m : ℕ) := (Ico a (a+m)).val.map tile
def harmonic (a m : ℕ) := ((pieces a m).map HR.Box.w).sum
def gaps (a m : ℕ) (H : ℝ) :=
  (pieces a m).map (fun t => (⟨t.w,H-t.h⟩ : HR.Box))
def tail (a m : ℕ) (u : HR.Box) : HR.Box := ⟨u.w - harmonic a m, u.h⟩

theorem harmonic_eq (a m : ℕ) :
    harmonic a m = ∑ i ∈ range m, (1 : ℝ)/((a:ℝ)+i) := by
  simp only [harmonic,pieces,Multiset.map_map, Function.comp_def,tile]
  change (∑ i ∈ Ico a (a+m), 1/(i:ℝ)) = _
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp only [Nat.cast_add]

private theorem reverse_index (a m : ℕ) :
    harmonic a m = ∑ i ∈ range m, (1 : ℝ) / ((a:ℝ)+(m-1-i:ℕ)) := by
  rw [harmonic_eq]
  apply sum_bij' (fun i _ => m-1-i) (fun i _ => m-1-i)
  · intro i hi; rw [mem_range] at *; omega
  · intro i hi; rw [mem_range] at *; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi
    rw [show m-1-(m-1-i) = i by omega]

private theorem pair_bounds {a m i : ℕ} (ha : 0 < a) (hi : i < m) :
    let d : ℝ := (a+m-1:ℕ)
    let u : ℝ := (a:ℝ)+i
    let v : ℝ := (a:ℝ)+(m-1-i:ℕ)
    4/((a:ℝ)+d) ≤ 1/u + 1/v ∧ 1/u + 1/v ≤ ((a:ℝ)+d)/((a:ℝ)*d) := by
  intro d u v
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < a+m-1 by omega)
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  have pu : 0 < u := by unfold u; positivity
  have pv : 0 < v := by unfold v; positivity
  have he : u+v = (a:ℝ)+d := by
    unfold u v d
    norm_cast
    omega
  have hv : (a:ℝ) ≤ v := by dsimp [v]; simp
  have hu : (a:ℝ) ≤ u := by dsimp [u]; simp
  have op : (a:ℝ)*d ≤ u*v := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),congrArg ((a:ℝ)*·) he]
  rw [one_div_add_one_div pu.ne' pv.ne']
  constructor
  · rw [← he,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (u-v)]
  · rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) op

theorem harmonic_bounds {a m : ℕ} (ha : 0 < a) :
    let d : ℝ := (a+m-1:ℕ)
    2*(m:ℝ) ≤ harmonic a m * ((a:ℝ)+d) ∧
      harmonic a m * (2*(a:ℝ)*d) ≤ m*((a:ℝ)+d) := by
  intro d
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  by_cases hm : m = 0
  · subst m; simp [harmonic_eq]
  have pd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < a+m-1 by omega)
  let S := (a:ℝ) + d
  have ps : 0 < S := add_pos pa pd
  have hs : harmonic a m + harmonic a m =
      ∑ i ∈ range m, ((1:ℝ) / ((a:ℝ) + i) + 1 / ((a:ℝ)+(m-1-i:ℕ))) := by
    rw [sum_add_distrib,←harmonic_eq,←reverse_index]
  have low : ∑ _i ∈ range m, 4/S ≤ harmonic a m + harmonic a m := by
    rw [hs]
    exact sum_le_sum fun i hi => (pair_bounds ha (mem_range.mp hi)).1
  have up : harmonic a m + harmonic a m ≤ ∑ _i ∈ range m, S/((a:ℝ)*d) := by
    rw [hs]
    exact sum_le_sum fun i hi => (pair_bounds ha (mem_range.mp hi)).2
  simp only [sum_const, card_range,nsmul_eq_mul, ← mul_div_assoc] at low up
  rw [div_le_iff₀ ps] at low
  rw [le_div_iff₀ (mul_pos pa pd)] at up
  dsimp [S] at low up
  constructor <;> linarith only [low,up]

theorem place_shelf {a m d w h : ℕ} {p : HR.Box}
    (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hw : (w:ℝ) ≤ d*p.w) (hh : (h:ℝ) ≤ d*p.h)
    (fitW : d*m*(a+(a+m-1)) ≤ w*2*a*(a+m-1)) (fitH : d ≤ h*(a+1)) :
    Part {p} (pieces a m + gaps a m p.h + {tail a m p}) := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  have pb : (0:ℝ) < ((a+m-1:ℕ):ℝ) := by exact_mod_cast (show 0 < a+m-1 by omega)
  have hmin : 1 / ((a:ℝ)+1) ≤ p.h := by
    apply le_of_mul_le_mul_left _ pd
    rw [← mul_div_assoc, mul_one]
    apply le_trans _ hh
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast fitH
  apply Part.shelf
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht
    have hi' : a ≤ i := (mem_Ico.mp (mem_val.mp hi)).1
    refine ⟨tile_good _, le_trans ?_ hmin⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · change harmonic a m ≤ p.w
    apply le_of_mul_le_mul_left _ pd
    apply le_trans _ hw
    apply le_of_mul_le_mul_right _ (show 0 < 2*(a:ℝ)*((a+m-1:ℕ):ℝ) by positivity)
    have hU := mul_le_mul_of_nonneg_left (harmonic_bounds (m:=m) ha).2 pd.le
    have ht : (d:ℝ)*m*((a:ℝ)+((a+m-1:ℕ):ℝ)) ≤ (w:ℝ)*2*a*((a+m-1:ℕ):ℝ) := by
      exact_mod_cast fitW
    linarith only [hU,ht]

#print axioms place_shelf
end P30


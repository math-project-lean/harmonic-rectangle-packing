import P30.Registry
import HR.Terminal
import HR.SpectrumSlotsGeometry

/-! End costs for a band of terminal rectangles. The inputs are integer
bounds on the width, the height range, and the possible starting bins. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def batch (m : ℕ) (g : ℕ → HR.Box) : Boxes := (range m).val.map g
def heightAt (j : ℕ) := (Q:ℝ) * b j
def mass : ℕ := ticks * bottomIndex^3

structure Band (m w lo hi p q extra : ℕ) : Prop where
  pmin : J ≤ p
  order : p ≤ q
  above : cut < lo
  lower : lo ≤ hi
  small : hi ≤ ticks
  upper_p : hi * p^3 ≤ mass
  below_p : mass < hi * (p+1)^3
  upper_q : lo * q^3 ≤ mass
  below_q : mass < lo * (q+1)^3
  end_fee : m*w*60 ≤ extra*p

structure Within (g : ℕ → HR.Box) (m w lo hi : ℕ) : Prop where
  sorted : ∀ i < m, (g i).h ≤ (g i).w
  width : ∀ i < m, Q * (g i).w ≤ w
  low : ∀ i < m, (lo:ℝ) ≤ Q * (g i).h
  high : ∀ i < m, Q * (g i).h ≤ hi

variable {m w lo hi p q extra i j : ℕ} {g : ℕ → HR.Box}
theorem heightAt_formula (j : ℕ) : heightAt j = (mass:ℝ) / ((j:ℝ)^3) := by
  rw [heightAt,b,← mul_div_assoc,show B = T*(J:ℝ)^3 by unfold T B;ring,←mul_assoc,scaled_T]
  simp only [mass,Nat.cast_mul,Nat.cast_pow]
  rfl

theorem heightAt_upper {h : ℕ} (hj : 0<j) (e : h*j^3 ≤ mass) :
    (h:ℝ) ≤ heightAt j := by
  rw [heightAt_formula,le_div_iff₀ (by positivity)]
  exact_mod_cast e

theorem heightAt_lower {h : ℕ} (hj : 0<j) (e : mass < h*j^3) :
    heightAt j < (h:ℝ) := by
  rw [heightAt_formula,div_lt_iff₀ (by positivity)]
  exact_mod_cast e

theorem heightAt_anti {i j : ℕ} (hi : 0 < i) (hij : i≤j) : heightAt j ≤ heightAt i :=
  mul_le_mul_of_nonneg_left (b_anti hi hij) Q_real_pos.le

theorem Band.ord (h : Band m w lo hi p q extra) (u : Within g m w lo hi) (e : i<m) :
    initialOrd (g i) ∧ p ≤ bin (g i).h ∧ bin (g i).h ≤ q := by
  have hp := J_pos.trans_le h.pmin
  have left : (g i).h ≤ b p := by
    apply le_of_mul_le_mul_left _ Q_real_pos
    exact (u.high i e).trans (heightAt_upper hp h.upper_p)
  have right : b (q+1) < (g i).h := by
    apply lt_of_mul_lt_mul_left _ Q_real_pos.le
    exact (heightAt_lower (Nat.succ_pos q) h.below_q).trans_le (u.low i e)
  have hh := (b_pos (Nat.succ_pos q)).trans right
  refine ⟨⟨⟨hh,u.sorted i e,left.trans ((b_anti J_pos h.pmin).trans_eq b_J)⟩,?_⟩,
    le_bin hh left,Nat.le_of_lt_succ (bin_lt (Nat.succ_pos q) right)⟩
  apply lt_of_mul_lt_mul_left _ Q_real_pos.le
  have hcut : (Q:ℝ)*(60.4*T/J) < ((cut+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one,show cut = 188900984370 by decide]
    norm_num [Q,T,J]
  exact hcut.trans_le ((Nat.cast_le.mpr h.above).trans (u.low i e))

private theorem end_ratio {r : HR.Box} (hr : Row r) (hj : J ≤ j) (e : j ≤ bin r.h) :
    r.h - b (bin r.h + 20) ≤ (60/(j:ℝ))*r.h := by
  let k := bin r.h
  have hk := J_pos.trans_le hr.index
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hjp : 0 < (j:ℝ) := by exact_mod_cast J_pos.trans_le hj
  have h := (b_sub_bounds hk (show k ≤ k + 20 by omega)).2
  push_cast at h
  have hnorm : (3 * B * ((k:ℝ)+20-k) / (k:ℝ)^4) / b k = 60/(k:ℝ) := by
    unfold b
    rw [show (k:ℝ)+20-k = 20 by ring]
    field_simp [B_pos.ne'];ring
  have hr' := div_le_div_of_nonneg_right h (b_pos hk).le
  change (b k - b (k+20)) / b k ≤ _ at hr'
  rw [hnorm, sub_div,div_self (b_pos hk).ne'] at hr'
  have hv := div_le_div_of_nonneg_left (b_pos (show 0<k+20 by omega)).le hr.1 hr.height.2
  have hmono : 60 / (k:ℝ) ≤ 60 / (j:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hjp (Nat.cast_le.mpr e)
  apply (div_le_iff₀ hr.1).mp
  rw [sub_div,div_self hr.1.ne']
  change 1 - b (k+20)/r.h ≤ _
  linarith only [hr',hv,hmono]

theorem startR_le {r : HR.Box} (hr : Row r) (hp : J ≤ p) (e : p ≤ bin r.h) :
    startR r ≤ r.h + 60/(p:ℝ)*r.w := by
  have hn := hr.1.le.trans hr.2.1
  have hc : 0 ≤ 60/(p:ℝ) := by positivity
  have hl : (quota r:ℝ)*r.h ≤ r.w :=
    (le_div_iff₀ hr.1).mp (Nat.floor_le (div_nonneg hn hr.1.le))
  have hu : r.w < ((quota r:ℝ)+1)*r.h := (div_lt_iff₀ hr.1).mp (Nat.lt_floor_add_one (r.w/r.h))
  have hq := mul_le_mul_of_nonneg_left (end_ratio hr hp e) (Nat.cast_nonneg (quota r))
  have hh := mul_le_mul_of_nonneg_left hl hc
  apply max_le (le_add_of_nonneg_right (mul_nonneg hc hn))
  unfold endLimit
  linarith only [hu,hq,hh]

theorem Band.ends (h : Band m w lo hi p q extra) (u : Within g m w lo hi) :
    Q * ((batch m g).map startR).sum ≤ (m*hi+extra:ℕ) ∧
    Q * ((batch m g).map startS).sum ≤ (m*hi:ℕ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast J_pos.trans_le h.pmin
  have e : (m:ℝ)*((60/(p:ℝ))*w) ≤ extra := by
    rw [←mul_div_right_comm,←mul_div_assoc,div_le_iff₀ hp]
    rw [show (m:ℝ)*(60*w) = m*w*60 by ring];exact_mod_cast h.end_fee
  have individual (i) (ei : i∈range m) :
      Q*startR (g i) ≤ (hi:ℝ)+60/(p:ℝ)*w ∧ Q*startS (g i) ≤ (hi:ℝ) := by
    have ei' := mem_range.mp ei
    obtain ⟨r,b,_⟩ := h.ord u ei'
    constructor
    · have s := mul_le_mul_of_nonneg_left (startR_le r.1 h.pmin b) Q_real_pos.le
      rw [mul_add,mul_left_comm (Q:ℝ) (60/(p:ℝ))] at s
      exact s.trans (add_le_add (u.high i ei')
        (mul_le_mul_of_nonneg_left (u.width i ei') (by positivity)))
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) Q_real_pos.le).trans (u.high i ei')
  simp only [batch,Multiset.map_map,Function.comp_def,Nat.cast_add,Nat.cast_mul]
  change Q*(∑ i ∈ range m, startR (g i)) ≤ _ ∧ Q*(∑ i ∈ range m, startS (g i)) ≤ _
  rw [mul_sum,mul_sum]
  constructor
  · apply (sum_le_sum (s:=range m) fun i hi => (individual i hi).1).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_add]
    exact add_le_add le_rfl e
  · simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range m) fun i hi => (individual i hi).2
end P30

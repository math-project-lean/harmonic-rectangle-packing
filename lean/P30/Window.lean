import P30.Spaced

/-! Two signed entries per family suffice for all sliding windows, even if
the family spans many thousands of bins. Each entry is evaluated for the
whole window. The terms before and after the interval cancel exactly. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def scale : ℕ := 2^36

def front (p u k c l : ℕ) : ℝ :=
  if p < l then (u:ℝ) + c*(heightAt l-heightAt (l+16))
  else if p < l+16 then (u:ℝ) + k - c*heightAt (l+16) else 0

def back (q u k c l : ℕ) : ℝ :=
  if q < l then (u:ℝ) + c*(heightAt l-heightAt (l+16))
  else if q < l+16 then (k:ℝ) - c*heightAt (l+16) else 0

def strip (p q u k d c l : ℕ) : ℝ :=
  front p u k c l - back q u d c l

def norm (l : ℕ) (z : ℝ) := (((l:ℝ)+15)*z)/(48*Q)

def rates (R S : ℕ) (f : ℕ → ℝ) : Tax := bill ((R:ℝ)/Q) ((S:ℝ)/Q) (fun l => norm l (f l))
def rent (R S : ℕ) : Tax := rates R S 0

structure Quote (m w lo hi p q extra u k d c : ℕ) : Prop extends Band m w lo hi p q extra where
  ceiling : c*hi ≤ k
  floor : d ≤ c*lo

variable {m w lo hi p q extra u k d c l : ℕ} {g : ℕ → HR.Box}

private theorem window_mem {r : HR.Box} (hr : Row r) (hl : J ≤ l)
    (h : bin r.h ∈ window l) :
    heightAt (l+16) < Q*r.h ∧ Q*r.h ≤ heightAt l := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp h
  exact ⟨mul_lt_mul_of_pos_left ((b_anti (Nat.succ_pos _) h2).trans_lt hr.height.1) Q_real_pos,
    mul_le_mul_of_nonneg_left (hr.height.2.trans (b_anti (J_pos.trans_le hl) h1)) Q_real_pos.le⟩

def wanted (g : ℕ → HR.Box) (m l : ℕ) :=
  (range m).filter (fun i => bin (g i).h ∈ window l)

private theorem window_bound (h : Band m w lo hi p q extra) (f : Within g m w lo hi) (l : ℕ) :
    load l (batch m g) ≤ norm l (∑ i ∈ wanted g m l, Q*(g i).w) := by
  have e : load l (batch m g) =
      ∑ i ∈ wanted g m l, (bin (g i).h:ℝ)*(g i).w/48 := by
    simp only [batch,load,Multiset.map_map,Function.comp_def,wanted,sum_filter,weight]
    rfl
  rw [e]
  have hs : (∑ i ∈ wanted g m l, (bin (g i).h:ℝ)*(g i).w/48) ≤
      ∑ i ∈ wanted g m l, ((l:ℝ)+15)*(g i).w/48 := by
    apply sum_le_sum
    intro i ei
    have hy := mem_filter.mp ei
    have hj : bin (g i).h ≤ l+15 := by have := (mem_Ico.mp hy.2).2; omega
    have hw := (h.ord f (mem_range.mp hy.1)).1.1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hw.1.le.trans hw.2.1)) (by norm_num)
  apply hs.trans
  rw [norm,←sum_div,←mul_sum,←mul_sum]
  apply le_of_eq
  field_simp [Q_real_pos.ne']

theorem Quote.clipped (h : Quote m w lo hi p q extra u k d c) (hl : J ≤ l)
    (h1 : p < l+16) (h2 : l ≤ q) :
    let x := if q < l+16 then (lo:ℝ) else heightAt (l+16)
    let z := if p < l then heightAt l else (hi:ℝ)
    x ≤ z ∧ (u:ℝ)+c*(z-x) ≤ strip p q u k d c l := by
  intro x z
  have hp := J_pos.trans_le h.pmin
  have hq := hp.trans_le h.order
  have hl' := J_pos.trans_le hl
  have hle : (lo:ℝ) ≤ heightAt l :=
    (heightAt_upper hq h.upper_q).trans (heightAt_anti hl' h2)
  have hhi : heightAt (l+16) ≤ (hi:ℝ) :=
    (heightAt_anti (Nat.succ_pos p) h1).trans (heightAt_lower (Nat.succ_pos p) h.below_p).le
  have hx : heightAt (l+16) ≤ heightAt l := heightAt_anti hl' (by omega)
  have hz : (lo:ℝ) ≤ hi := Nat.cast_le.mpr h.lower
  have he : (c:ℝ)*hi ≤ k := by exact_mod_cast h.ceiling
  have hf : (d:ℝ) ≤ c*lo := by exact_mod_cast h.floor
  constructor
  · dsimp [x,z]
    split <;> split <;> assumption
  · dsimp [x,z,strip,front,back]
    rw [ite_eq_right (not_lt.mpr h2),ite_eq_left h1]
    by_cases a : q < l+16 <;> by_cases b : p < l <;>
      simp only [a,b,ite_true,ite_false] <;> linarith only [he,hf]

theorem Quote.load_le (h : Quote m w lo hi p q extra u k d c) (f : Within g m w lo hi)
    (s : Envelope m g u c) (hl : J ≤ l) :
    load l (batch m g) ≤ norm l (strip p q u k d c l) := by
  apply (window_bound h.toBand f l).trans
  apply div_le_div_of_nonneg_right _ (by have := Q_real_pos;positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases present : p < l+16 ∧ l ≤ q
  · obtain ⟨hle,he⟩ := h.clipped hl present.1 present.2
    apply le_trans _ he
    refine s _ (filter_subset ..) _ _ hle ?_
    intro i ei
    obtain ⟨hi,hw⟩ := mem_filter.mp ei
    have hm := mem_range.mp hi
    obtain ⟨a,b⟩ := window_mem (h.toBand.ord f hm).1.1 hl hw
    constructor
    · split
      · exact f.low i hm
      · exact a.le
    · split
      · exact b
      · exact f.high i hm
  · have e : wanted g m l = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ei,hw⟩ := mem_filter.mp hi
      obtain ⟨_,a,b⟩ := h.toBand.ord f (mem_range.mp ei)
      obtain ⟨u,v⟩ := mem_Ico.mp hw
      exact present ⟨a.trans_lt v,u.trans b⟩
    rw [e,sum_empty]
    have := h.order
    unfold strip front back
    split_ifs <;> first | omega | simp

end P30

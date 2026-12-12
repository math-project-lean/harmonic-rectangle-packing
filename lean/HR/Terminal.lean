import HR.Fixed
import HR.Tally
import HR.Seed

/-! Every terminal update accounts for an exact physical piece; the rounding
widths in the ledger need not be realized by a geometric cut. -/
noncomputable section
namespace HR.Fixed
open Finset

theorem scaled_T : (Q:ℝ) * T = (ticks:ℝ) := by norm_num [T,Q,ticks]

theorem level_bounds (j : ℕ) (hj : 0 < j) :
    (level j:ℝ) ≤ (Q:ℝ) * b j ∧ (Q:ℝ) * b j < (level j:ℝ) + 1 := by
  have he : (Q:ℝ) * b j = ((ticks*bottomIndex^3 : ℕ):ℝ) / ((j^3:ℕ):ℝ) := by
    rw [b, ← mul_div_assoc, show B = T * (J:ℝ)^3 by unfold T B; ring, ←mul_assoc, scaled_T]
    simp only [Nat.cast_mul,Nat.cast_pow]; rfl
  rw [he, level_eq]
  have hp : 0 < j^3 := by positivity
  have hp' : 0 < ((j^3:ℕ):ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hp']
    exact_mod_cast Nat.div_mul_le_self (ticks * bottomIndex^3) (j^3)
  · rw [div_lt_iff₀ hp']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_succ_self ((ticks * bottomIndex^3) / j^3))

theorem ord_spec {u : Rect} {r : Box} {j : ℕ} (h : u.Holds r) (hs : r.h ≤ r.w)
    (hc : cut < u.h.lo) (_ht : u.h.hi ≤ ticks) (hj : bottomIndex ≤ j)
    (hl : level (j+1) < u.h.lo) (hu : u.h.hi ≤ level j) :
    initialOrd r ∧ bin r.h = j := by
  have hjp : 0 < j := J_pos.trans_le hj
  have hh : b (j+1) < r.h := by
    apply lt_of_mul_lt_mul_left _ Q_real_pos.le
    exact (level_bounds _ (Nat.succ_pos j)).2.trans_le
      ((show (level (j+1):ℝ)+1 ≤ (u.h.lo:ℝ) by exact_mod_cast hl).trans h.2.1)
  have rh : r.h ≤ b j := by
    apply le_of_mul_le_mul_left _ Q_real_pos
    exact h.2.2.trans ((Nat.cast_le.mpr hu).trans (level_bounds j hjp).1)
  have e : InBin j r.h := ⟨hh,rh⟩
  refine ⟨⟨⟨(b_pos (Nat.succ_pos j)).trans hh,hs,rh.trans ((b_anti J_pos hj).trans_eq b_J)⟩,?_⟩,e.index⟩
  apply lt_of_mul_lt_mul_left _ Q_real_pos.le
  have hx : (Q:ℝ)*(60.4*T/J) < ((cut+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one, show cut = 188900984370 from by decide]
    norm_num [Q,T,J]
  exact hx.trans_le ((Nat.cast_le.mpr hc).trans h.2.1)

theorem sent_bound {u : Rect} {r : Box} (h : u.Holds r) (hrow : Row r) :
    sent u ≤ quota r := by
  apply max_le
  · apply Nat.le_floor
    simpa using (one_le_div hrow.1).mpr hrow.2.1
  · apply Nat.le_floor
    rw [le_div_iff₀ hrow.1]
    apply le_of_mul_le_mul_left _ Q_real_pos
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg _)).trans (le_trans ?_ h.1.1)
    exact_mod_cast Nat.div_mul_le_self u.w.lo u.h.hi

theorem end_bound {u : Rect} {r : Box} {j : ℕ} (h : u.Holds r) (hrow : Row r)
    (he : bin r.h = j) : (Q:ℝ) * endLimit r ≤ (endWidth u j:ℝ) := by
  have he' : u.w.hi ≤ endWidth u j + sent u * level (j+20) := by
    unfold endWidth
    omega
  have hr : (Q:ℝ) * r.w ≤ (endWidth u j:ℝ) + (sent u:ℝ) * (level (j+20):ℝ) :=
    h.1.2.trans (by exact_mod_cast he')
  have hm : (sent u:ℝ) * (level (j+20):ℝ) ≤
      (quota r:ℝ) * ((Q:ℝ)*b (j+20)) :=
    mul_le_mul (Nat.cast_le.mpr (sent_bound h hrow)) (level_bounds _ (by omega)).1
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [endLimit,he,mul_sub,mul_left_comm (Q:ℝ) (quota r:ℝ)]
  linarith

theorem ordinary_bound {u : Rect} {r : Box} {j : ℕ} (h : u.Holds r) (hrow : Row r)
    (he : bin r.h = j) :
    (Q:ℝ) * startR r ≤ ((max u.h.hi (endWidth u j) : ℕ):ℝ) ∧
    (Q:ℝ) * startS r ≤ ((min u.h.hi (endWidth u j) : ℕ):ℝ) := by
  rw [startR,startS,Nat.cast_max,Nat.cast_min,mul_max_of_nonneg _ _ Q_real_pos.le,
    mul_min_of_nonneg _ _ Q_real_pos.le]
  exact ⟨max_le_max h.2.2 (end_bound h hrow he),min_le_min h.2.2 (end_bound h hrow he)⟩

theorem pieces_bound (u : Rect) : u.h.hi ≤ pieces u * ticks := by
  have ht : 0 < ticks := by decide
  unfold pieces
  have h := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self ((u.h.hi+ticks-1)/ticks))
  rw [Nat.succ_mul] at h
  omega

theorem auxiliary_bound {u : Rect} {r : Box} (h : u.Holds r) (hs : r.h ≤ r.w) :
    ∃ E : Multiset Box, Part {r} E ∧ (∀ e ∈ E, Row e) ∧
    (Q:ℝ) * longSum E ≤ ((pieces u * u.w.hi : ℕ):ℝ) ∧
    (Q:ℝ) * shortSum E ≤ (u.h.hi:ℝ) := by
  rcases (Side.nonneg_of_holds h.2).eq_or_lt with he|hp
  · refine ⟨0,Part.ignoreH he.symm,?_⟩
    simp [longSum,shortSum]
    positivity
  have hscl : (Q:ℝ)*r.h ≤ (pieces u:ℝ)*(ticks:ℝ) := h.2.2.trans (by exact_mod_cast pieces_bound u)
  have hc : 0 < pieces u := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc,Nat.cast_zero,zero_mul] at hscl
    exact (mul_pos Q_real_pos hp).not_ge hscl
  have hcr : 0 < (pieces u:ℝ) := Nat.cast_pos.mpr hc
  let d := r.h / (pieces u:ℝ)
  have hd : 0 < d := div_pos hp hcr
  have hde : (pieces u:ℝ) * d = r.h := mul_div_cancel₀ r.h hcr.ne'
  let v : Box := ⟨r.w,d⟩
  let E := Multiset.replicate (pieces u) v
  have hr : Row v := by
    refine ⟨hd,le_trans ?_ hs,?_⟩
    · change d ≤ r.h
      exact div_le_self hp.le (by exact_mod_cast hc)
    · change d ≤ T
      apply le_of_mul_le_mul_left _ Q_real_pos
      apply le_of_mul_le_mul_left _ hcr
      rw [mul_left_comm _ (Q:ℝ), hde, scaled_T]
      exact hscl
  have cut := (Part.swap r).trans (Part.split_equal hc hd.le hde)
  have sm := Part.eachMap (Multiset.replicate (pieces u) (⟨d,r.w⟩:Box)) id Box.swap
    (fun i _ => Part.swap i)
  have sm' : Part (Multiset.replicate (pieces u) (⟨d,r.w⟩:Box)) E := by
    simpa only [Multiset.map_id, Multiset.map_replicate, id_eq, Box.swap, E, v] using sm
  refine ⟨E,cut.trans sm',?_,?_,?_⟩
  · intro a ha
    rw [(Multiset.mem_replicate.mp ha).2]
    exact hr
  · simp only [longSum,E,v,Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,
      Nat.cast_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.1.2 hcr.le
  · simpa only [shortSum,E,v,Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,hde]
      using h.2.2

end HR.Fixed

import HR.Seed
import HR.FreeAreaPhase
import HR.EndAveragePotential

open MeasureTheory intervalIntegral Set
open scoped BigOperators

noncomputable section
namespace HR

/-- A strip after the horizontal equal-width subdivision. -/
structure EndBatchStrip (i : ℕ) (r : Box) : Prop where
  pos : 0 < r.h
  short_le : r.h ≤ r.w
  width_le : r.w ≤ 20 * r.h
  cap : r.h ≤ qTop i

def endBatchCount (e : Box) : ℕ := ⌈e.w / (20 * e.h)⌉₊

def endBatchSubstrip (e : Box) : Box := ⟨e.w / (endBatchCount e : ℝ), e.h⟩

def endBatchPieces (e : Box) : Multiset Box :=
  Multiset.replicate (endBatchCount e) (endBatchSubstrip e)

def endBatchStrips (E : Multiset Box) : Multiset Box := (E.map endBatchPieces).sum

private theorem endBatch_count_data {i : ℕ} {e : Box} (he : Root i e) :
    0 < endBatchCount e ∧
      (endBatchCount e : ℝ) * (endBatchSubstrip e).w = e.w ∧
      (endBatchCount e : ℝ) * e.h ≤ e.h + e.w / 20 ∧
      EndBatchStrip i (endBatchSubstrip e) := by
  obtain ⟨hs, hsw, hcap⟩ := he
  have hW := hs.trans_le hsw
  have hd : 0 < 20 * e.h := by positivity
  have hp : 0 < endBatchCount e := Nat.ceil_pos.mpr (div_pos hW hd)
  have hp0 : 0 < (endBatchCount e : ℝ) := by exact_mod_cast hp
  have hW' : (endBatchCount e : ℝ) * (endBatchSubstrip e).w = e.w :=
    mul_div_cancel₀ e.w hp0.ne'
  have hceil : e.w / (20 * e.h) ≤ (endBatchCount e : ℝ) := Nat.le_ceil _
  have hupper : (endBatchCount e : ℝ) < e.w / (20 * e.h) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hW.le hd.le)
  have hcancel : e.w / (20 * e.h) * e.h = e.w / 20 := by
    field_simp [hs.ne']
  have hcount : (endBatchCount e : ℝ) * e.h ≤ e.h + e.w / 20 := by
    have h := mul_le_mul_of_nonneg_right hupper.le hs.le
    rw [add_mul, hcancel, one_mul] at h
    linarith only [h]
  refine ⟨hp, hW', hcount, hs, ?_, ?_, hcap⟩
  · change e.h ≤ e.w / (endBatchCount e : ℝ)
    apply (le_div_iff₀ hp0).2
    rw [mul_comm]
    by_cases h : e.w ≤ 20 * e.h
    · have hp1 : endBatchCount e ≤ 1 := Nat.ceil_le.mpr
        (by simpa using (div_le_one hd).2 h)
      have hpeq : endBatchCount e = 1 := by omega
      simpa [hpeq] using hsw
    · have hlt := lt_of_not_ge h
      linarith only [hcount, hlt, hW]
  · change e.w / (endBatchCount e : ℝ) ≤ 20 * e.h
    rw [div_le_iff₀ hp0]
    simpa only [mul_comm (20 * e.h)] using (div_le_iff₀ hd).1 hceil

theorem endBatch_part_strips {i : ℕ} {E : Multiset Box} (he : ∀ e ∈ E, Root i e) :
    Part E (endBatchStrips E) ∧ ∀ r ∈ endBatchStrips E, EndBatchStrip i r := by
  constructor
  · simpa [endBatchStrips] using
      Part.each E id endBatchPieces (fun e h => by
        obtain ⟨hp, hW, _, hr⟩ := endBatch_count_data (he e h)
        exact Part.split_equal hp (hr.pos.le.trans hr.short_le) hW)
  · intro r hr
    have hex : ∃ e ∈ E, r ∈ endBatchPieces e := by
      induction E using Multiset.induction_on with
      | empty => simp [endBatchStrips] at hr
      | cons e E ih =>
        rw [endBatchStrips, Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add] at hr
        rcases hr with h | h
        · exact ⟨e, by simp, h⟩
        · obtain ⟨e', hE, hr'⟩ := ih (fun a ha => he a (Multiset.mem_cons_of_mem ha)) h
          exact ⟨e', Multiset.mem_cons_of_mem hE, hr'⟩
    obtain ⟨e, hm, h⟩ := hex
    have heq : r = endBatchSubstrip e := (Multiset.mem_replicate.mp h).2
    subst r
    exact (endBatch_count_data (he e hm)).2.2.2

def endBatchLeft (r : Box) (t : ℝ) : Box := ⟨r.w, t * r.h⟩

def endBatchRight (r : Box) (t : ℝ) : Box := endBatchLeft r (1 - t)

def endBatchRows (r : Box) (t : ℝ) : Multiset Box :=
  {endBatchLeft r t} + {endBatchRight r t}

theorem endBatch_reflect_mem {t : ℝ} (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
    1 - t ∈ Icc (0.12 : ℝ) 0.88 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem endBatch_phase_row_cap (i : ℕ) : (0.88 : ℝ) * qTop i ≤ T := by
  have hq : J ≤ q (i + 2) :=
    (by decide : J ≤ q 2).trans (q_strictMono.monotone (by omega))
  exact (qTop_delay i).le.trans ((b_anti J_pos hq).trans_eq b_J)

theorem endBatch_left_row {i : ℕ} {r : Box} {t : ℝ}
    (hr : EndBatchStrip i r) (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
    Row (endBatchLeft r t) ∧ (endBatchLeft r t).h ≤ 0.88 * qTop i := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 0.12).trans_le ht.1
  have hh : t * r.h ≤ 0.88 * qTop i :=
    (mul_le_mul_of_nonneg_right ht.2 hr.pos.le).trans
      (mul_le_mul_of_nonneg_left hr.cap (by norm_num))
  have htr : t ≤ 1 := ht.2.trans (by norm_num)
  exact ⟨⟨mul_pos ht0 hr.pos, (mul_le_of_le_one_left hr.pos.le htr).trans hr.short_le,
    hh.trans (endBatch_phase_row_cap i)⟩, hh⟩

theorem endBatch_part_rows {i : ℕ} {r : Box} {t : ℝ}
    (hr : EndBatchStrip i r) (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
    Part {r} (endBatchRows r t) := by
  have hl := (endBatch_left_row hr ht).1.1
  have hh := (endBatch_left_row hr (endBatch_reflect_mem ht)).1.1
  exact Part.vertical hl.le hh.le (by ring) rfl

theorem endBatch_window_iff {l : ℕ} {r : Box} (hl : J ≤ l) (hr : Row r) :
    bin r.h ∈ window l ↔ x l < r.h ∧ r.h ≤ z l := by
  unfold window x z
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(b_anti (Nat.succ_pos _) (by omega : bin r.h + 1 ≤ l + 16)).trans_lt
        hr.height.1, hr.height.2.trans (b_anti (J_pos.trans_le hl) h₁)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨le_bin hr.1 h₂, bin_lt (by omega) h₁⟩

theorem endBatch_gate_iff {l : ℕ} {r : Box} (_hl : J ≤ l) (hr : Row r)
    (hstrict : r.h < b (bin r.h)) : bin r.h < l + 16 ↔ x l ≤ r.h := by
  constructor
  · intro hj
    exact ((b_anti (Nat.succ_pos _) (by omega : bin r.h + 1 ≤ l + 16)).trans_lt
      hr.height.1).le
  · intro hx
    by_contra! hj
    exact (hstrict.trans_le (b_anti (by omega : 0 < l + 16) hj)).not_ge hx

private theorem endBatch_weight_le {l : ℕ} {r : Box} (hl : J ≤ l) (hr : Row r) :
    weight l r ≤ (if x l < r.h ∧ r.h ≤ z l then r.w / L l else 0) := by
  simp only [weight, endBatch_window_iff hl hr]
  split
  · rename_i h
    have hw : 0 ≤ r.w := hr.1.le.trans hr.2.1
    have hbin := (endBatch_window_iff hl hr).2 h
    have hj : bin r.h ≤ l + 15 := by
      have hh := (Finset.mem_Ico.1 hbin).2
      omega
    have hjr : (bin r.h : ℝ) ≤ (l : ℝ) + 15 := by exact_mod_cast hj
    calc
      _ ≤ ((l : ℝ) + 15) * r.w / 48 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjr hw) (by norm_num)
      _ = _ := by unfold L; rw [div_div_eq_mul_div]; ring
  · exact le_rfl

private theorem endBatch_debt_le {i l : ℕ} {r : Box} {t : ℝ}
    (hr : EndBatchStrip i r) (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
    debt l (endBatchLeft r t) ≤
      (if x l ≤ (endBatchLeft r t).h then endD (endBatchLeft r t).h r.w else 0) +
      (if x l ≤ r.h then (2.55 + 1.90) * 0.00135 * r.w else 0) := by
  have hheight : (endBatchLeft r t).h ≤ r.h :=
    mul_le_of_le_one_left hr.pos.le (ht.2.trans (by norm_num))
  have hnonneg : 0 ≤ (2.55 + 1.90) * 0.00135 * r.w := by
    have hw := hr.pos.le.trans hr.short_le
    positivity
  by_cases h : x l ≤ (endBatchLeft r t).h
  · have h' := h.trans hheight
    simp only [debt, h, h', ite_true, endD, remWidth, quota, remCost]
    simp only [endBatchLeft]
    ring_nf
    exact le_rfl
  · by_cases h' : x l ≤ r.h <;> simp [debt, h, h', hnonneg]

def endBatchPairCharge (l : ℕ) (r : Box) (t : ℝ) : ℝ :=
  endCharge (x l) (z l) (L l) r.w (endBatchLeft r t).h +
    endCharge (x l) (z l) (L l) r.w (endBatchRight r t).h

def endBatchMean (l : ℕ) (r : Box) : ℝ :=
  (∫ t in (0.12 : ℝ)..0.88, endBatchPairCharge l r t) / 0.76

def endBatchSurcharge (l : ℕ) (r : Box) : ℝ :=
  if x l ≤ r.h then 2 * (2.55 + 1.90) * 0.00135 * r.w else 0

theorem endBatch_rows_cost_le {i l : ℕ} {r : Box} {t : ℝ} (hl : J ≤ l)
    (hr : EndBatchStrip i r) (ht : t ∈ Icc (0.12 : ℝ) 0.88) :
    load l (endBatchRows r t) + debts l (endBatchRows r t) ≤
      endBatchPairCharge l r t + endBatchSurcharge l r := by
  have ht' := endBatch_reflect_mem ht
  have hw₁ := endBatch_weight_le hl (endBatch_left_row hr ht).1
  have hw₂ := endBatch_weight_le hl (endBatch_left_row hr ht').1
  have hd₁ := endBatch_debt_le (l := l) hr ht
  have hd₂ := endBatch_debt_le (l := l) hr ht'
  have hsum := add_le_add (add_le_add hw₁ hw₂) (add_le_add hd₁ hd₂)
  simp only [endBatchRows, load_add, load_one, debts, Multiset.map_add,
    Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    endBatchPairCharge, endCharge, endBatchRight, endBatchSurcharge, endBatchLeft]
  simp only [endBatchLeft] at hsum
  convert hsum using 1
  by_cases h : x l ≤ r.h <;> simp only [h, ite_true, ite_false] <;> ring_nf

private theorem endBatch_delta_le (l : ℕ) (hl : J ≤ l) :
    z l - x l ≤ 1.0007 * x l * L l := by
  have hJ : (45000 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlr : 0 < (l : ℝ) := by linarith
  have h₁ : 0 < (l : ℝ) + 16 := by positivity
  have h₂ : 0 < (l : ℝ) + 15 := by positivity
  have hinv : 1 / (l : ℝ) ≤ 1 / 45000 := one_div_le_one_div_of_le (by norm_num) hJ
  have hpoly :
      (1 + 15 * (1 / (l : ℝ))) *
        (1 + 16 * (1 / (l : ℝ)) + (256 / 3) * (1 / (l : ℝ)) ^ 2) ≤ 1.0007 := by
    calc
      _ ≤ (1 + 15 * (1 / (45000 : ℝ))) *
          (1 + 16 * (1 / (45000 : ℝ)) + (256 / 3) * (1 / (45000 : ℝ)) ^ 2) := by gcongr
      _ ≤ _ := by norm_num
  have heq : z l - x l = (x l * L l) *
      ((1 + 15 * (1 / (l : ℝ))) *
        (1 + 16 * (1 / (l : ℝ)) + (256 / 3) * (1 / (l : ℝ)) ^ 2)) := by
    unfold z x b L
    push_cast
    field_simp [hlr.ne', h₁.ne', h₂.ne']
    ring
  have hx : 0 < x l := b_pos (by omega)
  rw [heq, show (1.0007 : ℝ) * x l * L l = x l * L l * 1.0007 by ring]
  exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hx.le (L_pos l).le)

private theorem endBatch_mean_pieces_le {i l : ℕ} {e : Box} (he : Root i e) (hl : J ≤ l) :
    ((endBatchPieces e).map (fun r => endBatchMean l r + endBatchSurcharge l r)).sum ≤ pot l e := by
  obtain ⟨_, hW, hp, hr⟩ := endBatch_count_data he
  let s := endBatchSubstrip e
  have hx : 0 < x l := b_pos (by omega)
  have hxz : x l ≤ z l := b_anti (J_pos.trans_le hl) (by omega)
  have h := mean_endCharge_le_potential (x l) (z l) (L l) s.w e.w e.h (endBatchCount e)
    he.1 he.2.1 hr.short_le hW.symm hp hx hxz (L_pos l) (endBatch_delta_le l hl)
  have hprod : (endBatchCount e : ℝ) * endBatchSurcharge l s =
      if x l ≤ e.h then 2 * (2.55 + 1.90) * 0.00135 * e.w else 0 := by
    by_cases hc : x l ≤ e.h
    · simp only [endBatchSurcharge, s, endBatchSubstrip, hc, ite_true]
      change (endBatchCount e : ℝ) *
        (2 * (2.55 + 1.90) * 0.00135 * s.w) = _
      rw [← hW]
      ring
    · simp [endBatchSurcharge, s, endBatchSubstrip, hc]
  simp only [endBatchPieces, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  change (endBatchCount e : ℝ) * (endBatchMean l s + endBatchSurcharge l s) ≤ _
  rw [mul_add, hprod, endBatchMean, ← mul_div_assoc]
  exact h

theorem endBatch_mean_strips_le {i l : ℕ} {E : Multiset Box}
    (he : ∀ e ∈ E, Root i e) (hl : J ≤ l) :
    ((endBatchStrips E).map (fun r => endBatchMean l r + endBatchSurcharge l r)).sum ≤
      potentials l E := by
  induction E using Multiset.induction_on with
  | empty => simp [endBatchStrips, potentials]
  | cons e E ih =>
    simp only [endBatchStrips, potentials, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_add, Multiset.sum_add]
    exact add_le_add (endBatch_mean_pieces_le (he e (by simp)) hl)
      (ih (fun r hr => he r (Multiset.mem_cons_of_mem hr)))

end HR
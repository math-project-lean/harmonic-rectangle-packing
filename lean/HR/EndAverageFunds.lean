import HR.Funding
import HR.EndAverageBatch

open scoped BigOperators

noncomputable section
namespace HR

private theorem endFunds_past_succ (j : ℕ) (R : Multiset Box) :
    past (j + 1) R = past j R + now j R := by
  unfold past now
  rw [Multiset.filter_add_filter]
  have hzero : R.filter (fun r => bin r.h < j ∧ bin r.h = j) = 0 :=
    Multiset.filter_eq_nil.mpr (fun _ _ ⟨_, _⟩ => by omega)
  rw [hzero, add_zero]
  exact Multiset.filter_congr (fun _ _ => by omega)

private theorem endFunds_future_succ (j : ℕ) (R : Multiset Box) :
    future j R = now j R + future (j + 1) R := by
  unfold future now
  rw [Multiset.filter_add_filter]
  have hzero : R.filter (fun r => bin r.h = j ∧ j + 1 ≤ bin r.h) = 0 :=
    Multiset.filter_eq_nil.mpr (fun _ _ ⟨_, _⟩ => by omega)
  rw [hzero, add_zero]
  exact Multiset.filter_congr (fun _ _ => by omega)

private theorem endFunds_future_add (j : ℕ) (R S : Multiset Box) :
    future j (R + S) = future j R + future j S :=
  Multiset.filter_add _ R S

private theorem endFunds_past_new_gaps {j : ℕ} {G F : Multiset Box}
    (hF : ∀ r ∈ F, j + 1 ≤ bin r.h) :
    past (j + 1) (G + F) = past j G + now j G := by
  have hzero : past (j + 1) F = 0 :=
    Multiset.filter_eq_nil.mpr (fun r hr => not_lt.mpr (hF r hr))
  calc
    _ = past (j + 1) G + past (j + 1) F := Multiset.filter_add _ G F
    _ = _ := by rw [hzero, add_zero, endFunds_past_succ]

private theorem endFunds_spentR_succ {j : ℕ} {A G F : Multiset Box}
    (hF : ∀ r ∈ F, j + 1 ≤ bin r.h) :
    spentR (j + 1) A (G + F) =
      spentR j A G + ((now j A).map startR).sum + ((now j G).map newR).sum := by
  unfold spentR
  rw [endFunds_past_succ j A, endFunds_past_new_gaps hF]
  simp only [Multiset.map_add, Multiset.sum_add]
  ring

private theorem endFunds_spentS_succ {j : ℕ} {A G F : Multiset Box}
    (hF : ∀ r ∈ F, j + 1 ≤ bin r.h) :
    spentS (j + 1) A (G + F) =
      spentS j A G + ((now j A).map startS).sum + shortSum (now j G) := by
  unfold spentS shortSum
  rw [endFunds_past_succ j A, endFunds_past_new_gaps hF]
  simp only [Multiset.map_add, Multiset.sum_add]
  ring

private theorem endFunds_potentials_add (l : ℕ) (R S : Multiset Box) :
    potentials l (R + S) = potentials l R + potentials l S := by
  simp [potentials]

private theorem endFunds_debts_add (l : ℕ) (R S : Multiset Box) :
    debts l (R + S) = debts l R + debts l S := by
  simp [debts]

private theorem endFunds_pot_le (l : ℕ) {e : Box} (hp : 0 < e.h) (hw : e.h ≤ e.w) :
    pot l e ≤ 2.55 * e.w + 1.90 * e.h := by
  unfold pot
  split
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (by norm_num) (hp.le.trans hw)) (mul_nonneg (by norm_num) hp.le)

private theorem endFunds_sum_rel {α β : Type*} {R : α → β → Prop}
    {A : Multiset α} {B : Multiset β} (hAB : Multiset.Rel R A B)
    (f : α → ℝ) (g : β → ℝ) (h : ∀ a b, R a b → g b ≤ f a) :
    (B.map g).sum ≤ (A.map f).sum := by
  induction hAB with
  | zero => simp
  | @cons a b _ _ hab _ ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons] using add_le_add (h a b hab) ih

private theorem endFunds_linear_sum {α : Type*} (A : Multiset α) (f g : α → ℝ) :
    (A.map (fun a => 2.55 * f a + 1.90 * g a)).sum =
      2.55 * (A.map f).sum + 1.90 * (A.map g).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

/-- Charge the ends emitted in one bin, carrying unpaid split rows forward. -/
theorem Funds.step {k j : ℕ} {u v u' v' : ℝ} {A E₀ G D E F Q W : Multiset Box}
    (hf : Funds k j u v A E₀ G D E)
    (hQ : Multiset.Rel ApprovedEnd (now j (allRows A G D)) Q)
    (hF : ∀ r ∈ F, j + 1 ≤ bin r.h)
    (hW : ∀ e ∈ W, Root k e)
    (hu : u + longSum W ≤ u') (hv : v + shortSum W ≤ v') :
    Funds k (j + 1) u' v' A E₀ (G + F) D (E + Q + W) := by
  have hQ' : Multiset.Rel ApprovedEnd ((now j A + now j G) + now j D) Q := by
    simpa only [now, allRows, Multiset.filter_add] using hQ
  obtain ⟨QAG, QD, hQAG, hQD, rfl⟩ := Multiset.rel_add_left.mp hQ'
  obtain ⟨QA, QG, hQA, hQG, rfl⟩ := Multiset.rel_add_left.mp hQAG
  intro l hl
  have hA : potentials l QA ≤
      2.55 * ((now j A).map startR).sum + 1.90 * ((now j A).map startS).sum := by
    rw [← endFunds_linear_sum]
    exact endFunds_sum_rel hQA _ _ (fun r e h => by
      obtain ⟨hp, hw, _, hR, hS, _, _⟩ := h
      exact (endFunds_pot_le l hp hw).trans
        (add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
          (mul_le_mul_of_nonneg_left hS (by norm_num))))
  have hG : potentials l QG ≤ 2.55 * ((now j G).map newR).sum + 1.90 * shortSum (now j G) := by
    rw [shortSum, ← endFunds_linear_sum]
    exact endFunds_sum_rel hQG _ _ (fun r e h => by
      obtain ⟨hp, hw, hS, _, _, hR, _⟩ := h
      exact (endFunds_pot_le l hp hw).trans
        (add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
          (mul_le_mul_of_nonneg_left hS (by norm_num))))
  have hD : potentials l QD ≤ debts l (now j D) :=
    endFunds_sum_rel hQD _ _ (fun _ _ h => h.2.2.2.2.2.2 l)
  have hStore : potentials l W ≤ 2.55 * longSum W + 1.90 * shortSum W := by
    unfold longSum shortSum
    rw [← endFunds_linear_sum]
    exact Multiset.sum_map_le_sum_map _ _ (fun e he =>
      endFunds_pot_le l (hW e he).1 (hW e he).2.1)
  have hold := hf l hl
  rw [endFunds_future_succ j D, endFunds_debts_add] at hold
  simp only [endFunds_potentials_add]
  rw [endFunds_spentR_succ hF, endFunds_spentS_succ hF]
  linarith only [hold, hA, hG, hD, hStore, hu, hv]

/-- Replace the pending end potentials by the load and debt of the new rows. -/
theorem Funds.split {k j : ℕ} {u v : ℝ} {A E₀ G D E : Multiset Box}
    (hf : Funds k j u v A E₀ G D E) (hj : j ≤ q (k + 2))
    (he : ∀ e ∈ E, Root k e) :
    ∃ F, Part E F ∧ Fresh k F ∧ Funds (k + 1) j u v A E₀ G (D + F) 0 := by
  obtain ⟨F, hpart, hF, hcost⟩ := split_batch k E he
  have hfuture : future j F = F := by
    apply Multiset.filter_eq_self.mpr
    intro r hr
    obtain ⟨hrow, hcap⟩ := hF r hr
    exact hj.trans (le_bin hrow.1 (hcap.trans (qTop_delay k).le))
  refine ⟨F, hpart, hF, ?_⟩
  intro l hl
  rw [load_add, endFunds_future_add, hfuture, endFunds_debts_add, Finset.sum_range_succ]
  simp only [potentials, Multiset.map_zero, Multiset.sum_zero, add_zero] at ⊢
  have hold := hf l hl
  unfold potentials at hold
  have hnew := hcost l hl
  unfold potentials at hnew
  linarith only [hold, hnew]

end HR
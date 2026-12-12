import HR.Funding
import HR.SplitError
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! The funding invariant gives the uniform window bound and holds at initialization. -/

noncomputable section

namespace HR

private theorem row_quota_mul_le {r : Box} (hr : Row r) : (quota r : ℝ) * r.h ≤ r.w :=
  (le_div_iff₀ hr.1).mp (Nat.floor_le (div_nonneg (hr.1.le.trans hr.2.1) hr.1.le))

private theorem row_startS_nonneg {r : Box} (hr : Row r) : 0 ≤ startS r := by
  have hb : b (bin r.h + 20) ≤ r.h :=
    (b_anti (Nat.succ_pos (bin r.h)) (by omega)).trans hr.height.1.le
  have hq : (quota r : ℝ) * b (bin r.h + 20) ≤ r.w :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (row_quota_mul_le hr)
  exact le_min hr.1.le (sub_nonneg.mpr hq)

private theorem row_newR_nonneg {r : Box} (hr : Row r) : 0 ≤ newR r := by
  have hh := hr.1
  have hw := hh.trans_le hr.2.1
  unfold newR
  positivity

private theorem row_debt_nonneg (l : ℕ) {r : Box} (hr : Row r) : 0 ≤ debt l r := by
  have hh := hr.1
  have hw := hh.trans_le hr.2.1
  have hRem : 0 ≤ remWidth r := sub_nonneg.mpr (row_quota_mul_le hr)
  unfold debt
  split <;> positivity

private theorem root_pot_nonneg (l : ℕ) {k : ℕ} {e : Box} (he : Root k e) : 0 ≤ pot l e := by
  have hh := he.1
  have hw := hh.trans_le he.2.1
  unfold pot
  split <;> positivity

private theorem map_sum_nonneg {R : Multiset Box} {f : Box → ℝ}
    (hf : ∀ r ∈ R, 0 ≤ f r) : 0 ≤ (R.map f).sum := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact hf r hr

private theorem past_sum_le (j : ℕ) (f : Box → ℝ) (R : Multiset Box)
    (hf : ∀ r ∈ R, 0 ≤ f r) : ((past j R).map f).sum ≤ (R.map f).sum := by
  have hrest : 0 ≤ ((R.filter fun r => ¬ bin r.h < j).map f).sum :=
    map_sum_nonneg (fun r hr => hf r (Multiset.mem_of_mem_filter hr))
  calc
    _ ≤ ((past j R).map f).sum + ((R.filter fun r => ¬ bin r.h < j).map f).sum :=
      le_add_of_nonneg_right hrest
    _ = _ := by
      rw [← Multiset.sum_add, ← Multiset.map_add, past, Multiset.filter_add_not]

/-- The funding bound pays for split rows, and the two ordinary populations share one window. -/
theorem Funds.bound {P : Box} {k j : ℕ} {u v : ℝ} {A E₀ G D E : Multiset Box}
    (hf : Funds k j u v A E₀ G D E) (hs : Seed P A E₀) (hq : Quality G)
    (hd : ∀ r ∈ D, Row r) (he : ∀ e ∈ E, Root k e) (hu : u ≤ 0.0075) (hv : v ≤ 0.003)
    (l : ℕ) (hl : J ≤ l) : load l (allRows A G D) ≤ 0.98 := by
  obtain ⟨N, hN, hSpawn⟩ := hq.source
  obtain ⟨hNewR, hNewS⟩ := new_budget hN hSpawn
  have hOrd := ordinary_load hs.ordinary hSpawn hs.initialLoad hq.load l hl
  have hDebt : 0 ≤ debts l (future j D) :=
    map_sum_nonneg (fun r hr => row_debt_nonneg l (hd r (Multiset.mem_of_mem_filter hr)))
  have hPot : 0 ≤ potentials l E :=
    map_sum_nonneg (fun e hr => root_pot_nonneg l (he e hr))
  have hPastRA := past_sum_le j startR A
    (fun r hr => (hs.ordinary r hr).1.1.le.trans (le_max_left _ _))
  have hPastRG := past_sum_le j newR G (fun r hr => row_newR_nonneg (hq.rows r hr))
  have hPastSA := past_sum_le j startS A (fun r hr => row_startS_nonneg (hs.ordinary r hr).1)
  have hPastSG : shortSum (past j G) ≤ shortSum G :=
    past_sum_le j Box.h G (fun r hr => (hq.rows r hr).1.le)
  have hR : longSum E₀ + spentR j A G + u ≤ 0.022 := by
    unfold spentR
    linarith only [hs.rBudget, hPastRA, hPastRG, hNewR, hu]
  have hS : shortSum E₀ + spentS j A G + v ≤ 0.0131 := by
    unfold spentS
    linarith only [hs.sBudget, hPastSA, hPastSG, hNewS, hv]
  rw [allRows, load_add]
  linarith only [hf l hl, hDebt, hPot, hOrd, hR, hS, sum_splitErr k]

private theorem seed_potentials_le {P : Box} {A E₀ : Multiset Box}
    (hs : Seed P A E₀) (l : ℕ) :
    potentials l E₀ ≤ 2.55 * longSum E₀ + 1.90 * shortSum E₀ := by
  unfold potentials longSum shortSum
  calc
    _ ≤ (E₀.map fun e => 2.55 * e.w + 1.90 * e.h).sum := by
      apply Multiset.sum_map_le_sum_map
      intro e he
      have hh := (hs.auxiliary e he).1
      have hw := hh.trans_le (hs.auxiliary e he).2.1
      unfold pot
      split
      · rfl
      · positivity
    _ = _ := by rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]

/-- No ordinary row lies before the initial bin cutoff, so no end charge has been spent. -/
theorem Funds.start {P : Box} {A E₀ : Multiset Box} (hs : Seed P A E₀) :
    Funds 0 J₀ 0 0 A E₀ 0 0 E₀ := by
  intro l _
  have hA : past J₀ A = 0 := by
    unfold past
    apply Multiset.filter_eq_nil.mpr
    intro r hr
    exact not_lt_of_ge ((show J₀ ≤ J by decide).trans (hs.ordinary r hr).1.index)
  have hEmpty : past J₀ 0 = 0 := by simp [past]
  simpa [spentR, spentS, hA, hEmpty, future, debts, shortSum] using seed_potentials_le hs l

theorem seed_roots {P : Box} {A E₀ : Multiset Box} (hs : Seed P A E₀) :
    ∀ e ∈ E₀, Root 0 e := by
  intro e he
  have hr := hs.auxiliary e he
  refine ⟨hr.1, hr.2.1, ?_⟩
  change e.h ≤ b J₀
  calc
    _ ≤ T := hr.2.2
    _ = b J := b_J.symm
    _ ≤ _ := b_anti J₀_pos (by decide)

end HR

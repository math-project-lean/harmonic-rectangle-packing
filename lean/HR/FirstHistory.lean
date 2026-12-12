import HR.Funding
import HR.StartSchedule

/-! Successor identities for the physical and planning histories. -/

noncomputable section

namespace HR

private theorem filter_split {α : Type*} (s : Multiset α) (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hcover : ∀ a, p a ↔ q a ∨ r a) (hdis : ∀ a, ¬ (q a ∧ r a)) :
    s.filter p = s.filter q + s.filter r := by
  have hEmpty : s.filter (fun a => q a ∧ r a) = 0 :=
    Multiset.filter_eq_nil.mpr fun a _ => hdis a
  rw [Multiset.filter_add_filter, hEmpty, add_zero]
  exact Multiset.filter_congr fun a _ => hcover a

private theorem filter_lt_succ {α : Type*} (s : Multiset α) (f : α → ℕ) (j : ℕ) :
    s.filter (fun a => f a < j + 1) =
      s.filter (fun a => f a < j) + s.filter (fun a => f a = j) := by
  exact filter_split s _ _ _ (fun _ => by omega) (fun _ => by omega)

theorem future_decomp (j : ℕ) (R : Multiset Box) :
    future j R = now j R + future (j + 1) R := by
  unfold future now
  exact filter_split R _ _ _ (fun _ => by omega) (fun _ => by omega)

theorem early_decomp (i : ℕ) (R : Multiset Box) :
    early (i + 1) R = early i R + due i R :=
  filter_lt_succ R (fun r => phaseRank (bin r.h)) i

private theorem usedH_succ (j : ℕ) (H : Multiset Hit) :
    usedH (j + 1) H = usedH j H + stepH j H :=
  filter_lt_succ H (fun h => bin h.1.h) j

private theorem usedS_succ (j : ℕ) (S : Multiset Spare) :
    usedS (j + 1) S = usedS j S + stepS j S :=
  filter_lt_succ S mainBin j

theorem played_succ (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :
    played (j + 1) H S = played j H S + (stepH j H).map Prod.snd + mainList j S := by
  simp only [played, used, usedH_succ, usedS_succ, mainList, Multiset.map_add]
  ac_rfl

theorem emitted_succ (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) :
    emitted (j + 1) H S =
      emitted j H S + ((stepH j H).map hitsGap + (mainList j S).map (above (b j))) := by
  simp only [emitted, usedH_succ, usedS_succ, Multiset.map_add, main_gaps]
  ac_rfl

theorem Fresh.rows {k : ℕ} {F : Multiset Box} (h : Fresh k F) : ∀ r ∈ F, Row r :=
  fun r hr => (h r hr).1

theorem Fresh.bin {k : ℕ} {F : Multiset Box} (h : Fresh k F) {r : Box} (hr : r ∈ F) :
    q (k + 2) ≤ HR.bin r.h :=
  le_bin (h.rows r hr).1 ((h r hr).2.trans (qTop_delay k).le)

theorem Fresh.early {k : ℕ} {F : Multiset Box} (h : Fresh k F) : HR.early (k + 2) F = 0 := by
  unfold HR.early
  apply Multiset.filter_eq_nil.mpr
  intro r hr hi
  have hlt := (phaseRank_lt_iff (show 0 < k + 2 by omega)).mp hi
  exact hlt.not_ge (h.bin hr)

theorem Fresh.future {k j : ℕ} {F : Multiset Box} (h : Fresh k F) (hj : j ≤ q (k + 2)) :
    HR.future j F = F := by
  unfold HR.future
  exact Multiset.filter_eq_self.mpr fun _ hr => hj.trans (h.bin hr)

theorem allRows_rows {P : Box} {A E₀ G D : Multiset Box}
    (hs : Seed P A E₀) (hq : Quality G) (hd : ∀ r ∈ D, Row r) :
    ∀ r ∈ allRows A G D, Row r := by
  intro r hr
  simp only [allRows, Multiset.mem_add] at hr
  rcases hr with (ha | hg) | hD
  · exact (hs.ordinary r ha).1
  · exact hq.rows r hg
  · exact hd r hD

end HR


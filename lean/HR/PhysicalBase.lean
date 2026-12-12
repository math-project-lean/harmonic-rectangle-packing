import HR.Book
import HR.ReservoirRows
import HR.ReservoirPack
import HR.SpectrumGaps
import HR.FirstHistory
import HR.StartPartial
import HR.EndAverageFunds

/-! One physical bin. The provisional step can stop before using all the
intended labels, but only when the entire reservoir has been retired. -/
noncomputable section
namespace HR

def nextLabels (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) (N : Multiset ℕ) :=
  played j H S + (stepH j H).map Prod.snd + N
def addedGaps (j : ℕ) (H : Multiset Hit) (N : Multiset ℕ) :=
  (stepH j H).map hitsGap + N.map (above (b j))
def nextGaps (j : ℕ) (H : Multiset Hit) (S : Multiset Spare) (N : Multiset ℕ) :=
  emitted j H S + addedGaps j H N

structure Trial (P : Box) (A E₀ : Multiset Box) (k j : ℕ)
    (H : Multiset Hit) (S : Multiset Spare) (D C E : Multiset Box)
    (N : Multiset ℕ) (C' Q W : Multiset Box) : Prop where
  sub : N ≤ mainList j S
  shortfall : N ≠ mainList j S → C' = 0
  columns : Columns P j C'
  chargeR : longSum W + shortSum C' + longSum C' ≤ shortSum C + longSum C + vAt P.w j
  chargeS : shortSum W + shortSum C' + longSum C' ≤ shortSum C + longSum C
  roots : ∀ e ∈ E+Q+W, Root k e
  fresh : Fresh k (addedGaps j H N)
  fit : Part {sq} ((nextLabels j H S N).map tile +
    future (j+1) (allRows A (nextGaps j H S N) D) + C' + (E+Q+W))
  balance : ∀ u v, colR P j C + longSum W ≤ u → colS P j C + shortSum W ≤ v →
    Funds k (j+1) u v A E₀ (nextGaps j H S N) D (E+Q+W)

variable {P : Box} {A E₀ : Multiset Box} {k j : ℕ} {U : Multiset Offer}
  {H : Multiset Hit} {S : Multiset Spare} {D C E : Multiset Box}

theorem bin_limits (hj : j ∈ phase k) : J₀ ≤ j ∧ j+1 ≤ q (k+2) :=
  ⟨(q_ge_J₀ k).trans (phase_mem_iff.mp hj).1,
    (Nat.succ_le_of_lt (phase_mem_iff.mp hj).2).trans
      (q_strictMono.monotone (by omega))⟩

private theorem end_heights {R Q : Multiset Box} (hj : j ∈ phase k)
    (h : Multiset.Rel ApprovedEnd (now j R) Q) : ∀ e ∈ Q, Root k e := by
  have htop : b j ≤ qTop k :=
    b_anti (J₀_pos.trans_le (q_ge_J₀ k)) (phase_mem_iff.mp hj).1
  intro e he
  obtain ⟨Q',hq⟩ := Multiset.exists_cons_of_mem he
  rw [hq] at h
  obtain ⟨r,_,hr,_,hz⟩ := Multiset.rel_cons_right.mp h
  have hr' : r ∈ now j R := by rw [hz]; simp
  have hjr : bin r.h = j := (Multiset.mem_filter.mp hr').2
  have hle : r.h ≤ b j := le_of_not_gt fun hy => by
    have hh := bin_lt (J₀_pos.trans_le (bin_limits hj).1) hy
    omega
  exact ⟨hr.1,hr.2.1,hr.2.2.1.trans (hle.trans htop)⟩

theorem future_insert {j : ℕ} {A G D F : Multiset Box}
    (h : future j F = F) :
    future j (allRows A (G+F) D) = future j (allRows A G D) + F := by
  unfold future at *
  simp only [allRows, Multiset.filter_add,h]
  ac_rfl

theorem Book.trial (w : Book P A E₀ k j (k+2) U H S D C E)
    (hs : Seed P A E₀) (hj : j ∈ phase k) :
    ∃ N C' Q W, Trial P A E₀ k j H S D C E N C' Q W := by
  obtain ⟨hj₀,hj'⟩ := bin_limits hj
  have hrank := (phaseRank_eq_iff hj₀).mpr hj
  have rows := allRows_rows hs (w.plan.quality_used j) w.splitRows
  have he := ready_step w.plan hj₀ (by rw [hrank])
  obtain ⟨Q,hcut,hpay⟩ := fill_rows _ _
    (fun r hr => rows r (Multiset.mem_filter.mp hr).1) he
    (fun a ha => w.plan.valid a (Multiset.mem_filter.mp ha).1)
  obtain ⟨N,Z,C',W,hN,hZ,hcol,hc',hw,hR,hS⟩ :=
    columns_pack hs.reservoir hj₀ w.columns (mainList j S) (main_fit w.plan j)
  have sub : N ≤ mainList j S := Multiset.le_iff_exists_add.mpr ⟨Z,hN.symm⟩
  have hg : Fresh k (addedGaps j H N) := w.plan.fresh_gaps hj sub
  have wroot : ∀ e ∈ W, Root k e := by
    intro e hr
    obtain ⟨ep,ew,eh⟩ := hw e hr
    exact ⟨ep,ew,eh.trans (b_anti (J₀_pos.trans_le (q_ge_J₀ k)) (phase_mem_iff.mp hj).1)⟩
  refine ⟨N,C',Q,W,sub,?_,hc',hR,hS,?_,hg,?_,?_⟩
  · intro h
    exact hZ (by rintro rfl; simp at hN; exact h hN)
  · intro e hr
    rcases Multiset.mem_add.mp hr with h|h
    · exact (Multiset.mem_add.mp h).elim (w.roots e) (end_heights hj hpay e)
    · exact wroot e h
  · have hstep := w.fit
    rw [floorPlan,future_decomp] at hstep
    have step := hstep.trans ((((hcut.extra _).extraLeft _).parallel hcol).extra E)
    apply step.trans
    apply Part.congr
    rw [nextGaps,future_insert (hg.future hj'),nextLabels,Multiset.map_add,Multiset.map_add]
    unfold addedGaps
    ac_rfl
  · intro u v hu hv
    exact w.balance.step hpay (fun _ hr => hj'.trans (hg.bin hr)) wroot hu hv

end HR

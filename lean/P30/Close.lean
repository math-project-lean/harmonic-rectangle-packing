import P30.Balance

/-! A closed collection of cuts really is a partition. Matching is by
multiplicity. A component without an input cannot contribute any positive
area, hence cannot be used to pay for even one required tile. -/
noncomputable section
namespace P30
open HR HR.Fixed
variable {D : Multiset Job} {U V : Ports} {B : Boxes}

private theorem tiles_pos (h : ∀ j ∈ D, j.Valid) :
    ∀ n ∈ labels D, 0 < n := by
  induction D using Multiset.induction_on with
  | empty => simp [labels]
  | cons j D ih =>
    have eq : labels (j ::ₘ D) = j.tiles + labels D := by simp [labels]
    rw [eq]
    intro n hn
    exact (Multiset.mem_add.mp hn).elim ((h j (by simp)).2.1 n)
      (ih (fun i hi => h i (Multiset.mem_cons_of_mem hi)) n)

private theorem price_nonneg (h : ∀ j ∈ D, j.Valid) : 0 ≤ price D := by
  induction D using Multiset.induction_on with
  | empty => simp [price]
  | cons j D ih =>
    have eq : price (j ::ₘ D) = j.cost + price D := by simp [price]
    rw [eq]
    exact fun k => add_nonneg ((h j (by simp)).2.2.1 k)
      (ih (fun i hi => h i (Multiset.mem_cons_of_mem hi)) k)

private theorem vanishing_labels {N : Labels} (h : ∀ n ∈ N, 0<n)
    (ha : area (N.map HR.tile) ≤ 0) : N = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast h n hn
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hn
  have hp : 0 < (HR.tile n).area := by unfold HR.tile HR.Box.area; dsimp; positivity
  have ht : 0 ≤ area (t.map HR.tile) := by
    apply area_nonneg
    intro b hb
    obtain ⟨m,_,rfl⟩ := Multiset.mem_map.mp hb
    exact tile_good _
  rw [Multiset.map_cons,area_cons] at ha
  exact (add_pos_of_pos_of_nonneg hp ht).not_ge ha

private theorem nonneg_least (V : Ports) : 0 ≤ least V := by
  apply area_nonneg
  intro b hb
  obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hb
  unfold HR.Box.good lowBox
  exact ⟨div_nonneg (Nat.cast_nonneg _) Q_real_pos.le,div_nonneg (Nat.cast_nonneg _) Q_real_pos.le⟩

private theorem vanishing_ports (h : ∀ v ∈ V, 0 < (lowBox v).area)
    (ha : least V ≤ 0) : V = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro v hv
  have hp := h v hv
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [least_cons] at ha
  exact (add_pos_of_pos_of_nonneg hp (nonneg_least t)).not_ge ha

private theorem dormant (hd : ∀ j ∈ D, j.Valid)
    (hV : ∀ v ∈ V, 0 < (lowBox v).area)
    (bal : U + returns D = needs D + V)
    (dead : ¬ ∃ j ∈ D, j.src ∈ U) :
    labels D = 0 ∧ U = V := by
  have hle : U ≤ V := by
    refine Multiset.le_iff_count.mpr fun v => ?_
    by_cases hv : v ∈ U
    · have hn : v ∉ needs D := by
        intro h
        obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
        exact dead ⟨j,hj,hv⟩
      have e := congrArg (Multiset.count v) bal
      rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr hn,zero_add] at e
      exact e ▸ Nat.le_add_right _ _
    · simp [Multiset.count_eq_zero.mpr hv]
  obtain ⟨F,hF⟩ := Multiset.le_iff_exists_add.mp hle
  rw [hF,add_left_comm (needs D)] at bal
  have he := add_left_cancel bal
  have ht := total_area hd
  rw [he, least_add] at ht
  have hle' : 0 ≤ area ((labels D).map HR.tile) := by
    apply area_nonneg
    intro b hb
    obtain ⟨m,_,rfl⟩ := Multiset.mem_map.mp hb
    exact tile_good _
  have hz : F = 0 := vanishing_ports
    (fun v hv => hV v (by rw [hF];exact Multiset.mem_add.mpr (.inr hv)))
    (by linarith only [ht,hle'])
  exact ⟨vanishing_labels (tiles_pos hd) (by linarith only [ht,nonneg_least F]), by simp [hF,hz]⟩

theorem assemble (hd : ∀ j ∈ D, j.Valid) (hV : ∀ v ∈ V, 0 < (lowBox v).area)
    (bal : U + returns D = needs D + V) (real : Multiset.Rel Rect.Holds U B) :
    Out B V (labels D) (price D) := by
  classical
  induction D using Multiset.strongInductionOn generalizing U B with
  | _ D ih =>
    by_cases pick : ∃ j ∈ D, j.src ∈ U
    · obtain ⟨j,hj,hjU⟩ := pick
      have job := hd j hj
      obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem hj
      obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hjU
      obtain ⟨b,F,hb,hF,rfl⟩ := Multiset.rel_cons_left.mp real
      have eq : j.dst + W + returns L = needs L + V := by
        have e : j.src ::ₘ (W + (j.dst + returns L)) = j.src ::ₘ (needs L + V) := by
          simpa only [returns,needs,Multiset.map_cons,Multiset.sum_cons,Multiset.cons_add] using bal
        rw [add_comm j.dst,add_assoc]
        rw [Multiset.cons_inj_right] at e
        exact e
      have a := (job.2.2.2 b hb).parallel (Out.id hF)
      simp only [add_zero] at a
      rw [←Multiset.singleton_add]
      rw [show labels (j ::ₘ L) = j.tiles + labels L by simp [labels],
          show price (j ::ₘ L) = j.cost + price L by simp [price]]
      exact a.feed (fun B' hr => ih L (Multiset.lt_cons_self L j)
        (fun k hk => hd k (Multiset.mem_cons_of_mem hk)) eq hr)
    · have h := dormant hd hV bal pick
      rw [h.1,←h.2]
      exact (Out.id real).mono (price_nonneg hd)

#print axioms assemble
end P30


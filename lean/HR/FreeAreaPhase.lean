import HR.Bins
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace HR

theorem q_ge_J₀ (i : ℕ) : J₀ ≤ q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change J₀ ≤ (102 * q i + 99) / 100
    omega

/-- The integer gap and the two rational bounds for a phase step, as in §4. -/
theorem q_step (i : ℕ) :
    J₀ ≤ q i ∧ q i + 899 ≤ q (i + 1) ∧
      (1.02 : ℝ) * (q i : ℝ) ≤ (q (i + 1) : ℝ) ∧
      (q (i + 1) : ℝ) < (1.0201 : ℝ) * (q i : ℝ) := by
  have hq : 44981 ≤ q i := q_ge_J₀ i
  have he : q (i + 1) = (102 * q i + 99) / 100 := rfl
  have hlo : 102 * q i ≤ 100 * q (i + 1) := by rw [he]; omega
  have hhi : 100 * q (i + 1) ≤ 102 * q i + 99 := by rw [he]; omega
  have hrq : (44981 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq
  have hrlo : (102 : ℝ) * (q i : ℝ) ≤ 100 * (q (i + 1) : ℝ) := by
    exact_mod_cast hlo
  have hrhi : (100 : ℝ) * (q (i + 1) : ℝ) ≤ 102 * (q i : ℝ) + 99 := by
    exact_mod_cast hhi
  refine ⟨q_ge_J₀ i, ?_, by linarith only [hrlo], by linarith only [hrhi, hrq]⟩
  rw [he]
  omega

theorem q_strictMono : StrictMono q :=
  strictMono_nat_of_lt_succ fun i => by have h := (q_step i).2.1; omega

/-- The children of a physical phase are below the top of the phase two steps later. -/
theorem qTop_delay (i : ℕ) : (0.88 : ℝ) * qTop i < qTop (i + 2) := by
  have hqi : (0 : ℝ) < (q i : ℝ) := by
    exact_mod_cast J₀_pos.trans_le (q_ge_J₀ i)
  have hq2 : (0 : ℝ) < (q (i + 2) : ℝ) := by
    exact_mod_cast J₀_pos.trans_le (q_ge_J₀ (i + 2))
  have hstep : (q (i + 2) : ℝ) ≤ (1.0201 : ℝ)^2 * (q i : ℝ) := by
    calc
      (q (i + 2) : ℝ) ≤ (1.0201 : ℝ) * (q (i + 1) : ℝ) :=
        ((q_step (i + 1)).2.2.2).le
      _ ≤ (1.0201 : ℝ) * ((1.0201 : ℝ) * (q i : ℝ)) :=
        mul_le_mul_of_nonneg_left ((q_step i).2.2.2).le (by norm_num)
      _ = _ := by ring
  have hcube : (q (i + 2) : ℝ)^3 ≤ ((1.0201 : ℝ)^2 * (q i : ℝ))^3 := by
    gcongr
  unfold qTop b
  apply (lt_div_iff₀ (pow_pos hq2 3)).2
  calc
    (0.88 : ℝ) * (B / (q i : ℝ)^3) * (q (i + 2) : ℝ)^3
        ≤ (0.88 : ℝ) * (B / (q i : ℝ)^3) *
          ((1.0201 : ℝ)^2 * (q i : ℝ))^3 :=
      mul_le_mul_of_nonneg_left hcube
        (mul_nonneg (by norm_num) (div_nonneg B_pos.le (by positivity)))
    _ = (0.88 : ℝ) * (1.0201 : ℝ)^6 * B := by field_simp
    _ < B := by nlinarith only [B_pos]

private theorem q_index_le (i : ℕ) : J₀ + i ≤ q i := by
  induction i with
  | zero => change J₀ + 0 ≤ J₀; omega
  | succ i ih =>
    have h := (q_step i).2.1
    omega

private theorem phaseRank_exists (j : ℕ) : ∃ i : ℕ, j < q (i + 1) :=
  ⟨j, by have h := q_index_le (j + 1); omega⟩

/-- The first phase with right endpoint strictly larger than the bin. -/
def phaseRank (j : ℕ) : ℕ := Nat.find (phaseRank_exists j)

theorem phaseRank_le_iff {i j : ℕ} : phaseRank j ≤ i ↔ j < q (i + 1) := by
  constructor
  · intro h
    have hs : j < q (phaseRank j + 1) := Nat.find_spec (phaseRank_exists j)
    exact hs.trans_le (q_strictMono.monotone (Nat.add_le_add_right h 1))
  · exact Nat.find_min' (phaseRank_exists j)

theorem lt_phaseRank_iff {i j : ℕ} : i < phaseRank j ↔ q (i + 1) ≤ j := by
  rw [← not_le, phaseRank_le_iff, not_lt]

theorem phaseRank_lt_iff {i j : ℕ} (hi : 0 < i) :
    phaseRank j < i ↔ j < q i := by
  cases i with
  | zero => omega
  | succ i => exact Nat.lt_succ_iff.trans phaseRank_le_iff

theorem phase_mem_iff {i j : ℕ} : j ∈ phase i ↔ q i ≤ j ∧ j < q (i + 1) :=
  Finset.mem_Ico

theorem phaseRank_mem {j : ℕ} (hj : J₀ ≤ j) : j ∈ phase (phaseRank j) := by
  refine phase_mem_iff.mpr ⟨?_, phaseRank_le_iff.mp le_rfl⟩
  cases hi : phaseRank j with
  | zero => exact hj
  | succ i =>
    exact (lt_phaseRank_iff (i := i)).mp (by omega)

theorem phaseRank_eq_iff {i j : ℕ} (hj : J₀ ≤ j) : phaseRank j = i ↔ j ∈ phase i := by
  constructor
  · rintro rfl
    exact phaseRank_mem hj
  · intro h
    obtain ⟨hlo, hhi⟩ := phase_mem_iff.mp h
    refine le_antisymm (phaseRank_le_iff.mpr hhi) ?_
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact (lt_phaseRank_iff.mpr hlo)

theorem phaseRank_mono : Monotone phaseRank := by
  intro j k hjk
  exact phaseRank_le_iff.mpr (hjk.trans_lt (phaseRank_le_iff.mp le_rfl))

/-- A requested tile is in the phase of its row or in the next phase. -/
theorem eligible_phaseRank {j k : ℕ} (h : eligible j k) :
    phaseRank j ≤ phaseRank k ∧ phaseRank k ≤ phaseRank j + 1 := by
  refine ⟨phaseRank_mono (by exact le_trans (Nat.le_add_right j 4) h.1), ?_⟩
  apply phaseRank_le_iff.mpr
  have hj : j < q (phaseRank j + 1) := phaseRank_le_iff.mp le_rfl
  have hg := (q_step (phaseRank j + 1)).2.1
  have hk := h.2
  omega

/-- A row below the delayed height bound belongs to a phase at least two steps later. -/
theorem row_phaseRank_delay {i : ℕ} {r : Box} (hr : Row r)
    (hh : r.h ≤ (0.88 : ℝ) * qTop i) : i + 2 ≤ phaseRank (bin r.h) := by
  have hbin : q (i + 2) ≤ bin r.h :=
    le_bin hr.1 (hh.trans (qTop_delay i).le)
  have h := (lt_phaseRank_iff (i := i + 1)).mpr hbin
  omega

end HR
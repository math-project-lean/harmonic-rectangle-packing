import HR.ReservoirColumns

/-! Exact initial balances for the equal-width reservoir partition. -/

noncomputable section

namespace HR

open Finset

theorem columns_start_eq {P : Box} (hp : ReservoirInput P) :
    ∃ C, Part {P} C ∧ Columns P J₀ C ∧ colR P J₀ C = 0 ∧ colS P J₀ C = 0 := by
  let k := ⌈P.w / U0⌉₊
  let c : Box := ⟨v0 P.w, P.h⟩
  let C := Multiset.replicate k c
  have hpw : 0 < P.w :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 T_pos)).trans_le hp.min_x
  have hph : 0 < P.h := hpw.trans_le hp.order
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hpw U0_pos)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hv : 0 < v0 P.w := v0_pos hp.min_x
  have hfit : (k : ℝ) * v0 P.w = P.w := mul_div_cancel₀ P.w hk'
  have hidx : colIdx J₀ = 0 :=
    (colIdx_eq_iff le_rfl).2 ⟨by simp, startCol_zero ▸ startCol_strictMono Nat.zero_lt_one⟩
  have hquot : P.w / v0 P.w = (k : ℝ) := (div_eq_iff hv.ne').2 hfit.symm
  have hbase : P.w * P.h / v0 P.w = (k : ℝ) * P.h := calc
    _ = (P.w / v0 P.w) * P.h := by ring
    _ = _ := by rw [hquot]
  have hshort : shortSum C = (k : ℝ) * P.h := by simp [shortSum, C, c, nsmul_eq_mul]
  have hlong : longSum C = P.w := by simpa [longSum, C, c, nsmul_eq_mul] using hfit
  have hS : colS P J₀ C = 0 := by
    change P.w * P.h / v0 P.w +
        (∑ d ∈ range (colIdx J₀),
          (b (startCol (d + 1)) / (1 - b (startCol (d + 1)))) / vD P.w d)
        - shortSum C + P.w - longSum C = 0
    simp [hidx, hbase, hshort, hlong]
  have hR : colR P J₀ C = 0 := by
    change colS P J₀ C + (∑ j ∈ Ico J₀ J₀, vAt P.w j) = 0
    simp [hS]
  refine ⟨C, Part.split_equal hk hv.le hfit, ?_, hR, hS⟩
  intro u hu
  obtain rfl : u = c := Multiset.eq_of_mem_replicate hu
  simpa [c, vAt, hidx] using hph

end HR

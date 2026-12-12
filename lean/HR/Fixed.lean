import HR.CoreRect
import HR.Shape

namespace HR.Fixed

theorem units_eq (n : ℕ) : units n = Q / n := by
  by_cases h : n = 0
  · simp [units,h]
  have hn := Nat.pos_of_ne_zero h
  have he : Q = (2^54 % n)*2^26 + n*((2^54 / n)*2^26) := by
    rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mod_add_div]
    decide
  rw [units,he,Nat.add_mul_div_left _ _ hn,add_comm]

theorem Q_pos : 0 < Q := by decide

theorem Q_real_pos : 0 < (Q : ℝ) := Nat.cast_pos.mpr Q_pos

namespace Side

def Holds (u : Side) (x : ℝ) : Prop :=
  (u.lo : ℝ) ≤ (Q : ℝ) * x ∧ (Q : ℝ) * x ≤ (u.hi : ℝ)

theorem ok_iff (u : Side) : u.ok = true ↔ 0 < u.lo ∧ u.lo ≤ u.hi := by
  simp [ok]

theorem exact_holds (n : ℕ) : (exact n).Holds ((n : ℝ) / (Q : ℝ)) := by
  simp [exact, Holds, mul_div_cancel₀ _ Q_real_pos.ne']

theorem exact_zero_holds : (exact 0).Holds 0 := by
  simpa using exact_holds 0

theorem enclosed_holds (n : ℕ) {x : ℝ}
    (hl : (n : ℝ) / (Q : ℝ) ≤ x) (hu : x ≤ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)) :
    (enclosed n).Holds x := by
  constructor
  · exact (div_le_iff₀' Q_real_pos).mp hl
  · exact (le_div_iff₀' Q_real_pos).mp hu

theorem recip_holds {n : ℕ} (hn : 0 < n) : (recip n).Holds (1 / (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : Q / n * n ≤ Q := Nat.div_mul_le_self Q n
  have hhi : Q ≤ (Q / n + 1) * n := by
    have hmod := Nat.mod_lt Q hn
    have hdiv := Nat.mod_add_div Q n
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Q / n) n]
    omega
  rw [recip,units_eq]
  change ((Q / n : ℕ) : ℝ) ≤ (Q : ℝ) * (1 / (n : ℝ)) ∧
    (Q : ℝ) * (1 / (n : ℝ)) ≤ ((Q / n + 1 : ℕ) : ℝ)
  rw [mul_one_div]
  constructor
  · exact (le_div_iff₀ hnR).mpr (by exact_mod_cast hlo)
  · exact (div_le_iff₀ hnR).mpr (by exact_mod_cast hhi)

theorem add_holds {a b : Side} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x + y) := by
  change (((a.lo + b.lo : ℕ) : ℝ) ≤ (Q : ℝ) * (x + y)) ∧
    (Q : ℝ) * (x + y) ≤ ((a.hi + b.hi : ℕ) : ℝ)
  simpa only [Nat.cast_add, mul_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem nonneg_of_holds {a : Side} {x : ℝ} (ha : a.Holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg a.lo).trans ha.1) Q_real_pos

theorem pos_of_ok_holds {a : Side} {x : ℝ} (hok : a.ok = true) (ha : a.Holds x) : 0 < x :=
  pos_of_mul_pos_right ((Nat.cast_pos.mpr ((ok_iff a).mp hok).1).trans_le ha.1) Q_real_pos.le

theorem le_of_holds {a b : Side} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) (hab : a.hi ≤ b.lo) : x ≤ y :=
  le_of_mul_le_mul_left (ha.2.trans ((Nat.cast_le.mpr hab).trans hb.1)) Q_real_pos

theorem lt_of_holds {a b : Side} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) (hab : a.hi < b.lo) : x < y :=
  lt_of_mul_lt_mul_left (ha.2.trans_lt ((Nat.cast_lt.mpr hab).trans_le hb.1)) Q_real_pos.le

/-- Saturation at zero preserves the enclosure for a nonnegative actual difference. -/
theorem sub_holds {a b : Side} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) (hxy : y ≤ x) : (a.sub b).Holds (x - y) := by
  have hscale := mul_le_mul_of_nonneg_left hxy Q_real_pos.le
  have hu : b.lo ≤ a.hi := Nat.cast_le.mp (hb.1.trans (hscale.trans ha.2))
  change (((a.lo - b.hi : ℕ) : ℝ) ≤ (Q : ℝ) * (x - y)) ∧
    (Q : ℝ) * (x - y) ≤ ((a.hi - b.lo : ℕ) : ℝ)
  constructor
  · by_cases hl : b.hi ≤ a.lo
    · rw [Nat.cast_sub hl, mul_sub]
      exact sub_le_sub ha.1 hb.2
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl), Nat.cast_zero]
      exact mul_nonneg Q_real_pos.le (sub_nonneg.mpr hxy)
  · rw [Nat.cast_sub hu, mul_sub]
    exact sub_le_sub ha.2 hb.1

theorem sub_holds_of_bounds {a b : Side} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) (hab : b.hi ≤ a.lo) :
    (a.sub b).Holds (x - y) :=
  sub_holds ha hb (le_of_holds hb ha hab)

theorem min_holds {a b : Side} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.min b).Holds (Min.min x y) := by
  simpa only [Holds, Side.min, Nat.cast_min, mul_min_of_nonneg _ _ Q_real_pos.le] using
    And.intro (min_le_min ha.1 hb.1) (min_le_min ha.2 hb.2)

theorem max_holds {a b : Side} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.max b).Holds (Max.max x y) := by
  simpa only [Holds, Side.max, Nat.cast_max, mul_max_of_nonneg _ _ Q_real_pos.le] using
    And.intro (max_le_max ha.1 hb.1) (max_le_max ha.2 hb.2)

end Side

namespace Rect

def Holds (u : Rect) (b : HR.Box) : Prop := u.w.Holds b.w ∧ u.h.Holds b.h

theorem ordered_holds {a b : Side} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (ordered a b).Holds (HR.Box.sorted ⟨x, y⟩) :=
  ⟨Side.max_holds ha hb, Side.min_holds ha hb⟩

theorem tile_holds {n : ℕ} (hn : 0 < n) : (tile n).Holds (HR.tile n) := by
  refine ⟨Side.recip_holds hn, ?_⟩
  simpa only [tile, HR.tile, Nat.cast_succ] using Side.recip_holds (Nat.succ_pos n)

theorem pos_of_ok_holds {u : Rect} {b : HR.Box} (hok : u.ok = true) (hu : u.Holds b) :
    0 < b.w ∧ 0 < b.h := by
  have h : u.h.ok = true ∧ u.w.ok = true := by simpa [ok] using hok
  exact ⟨Side.pos_of_ok_holds h.2 hu.1, Side.pos_of_ok_holds h.1 hu.2⟩

end Rect
end HR.Fixed

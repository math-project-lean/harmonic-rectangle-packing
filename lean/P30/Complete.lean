import P30.Anchors
import P30.CheckSlice
import P30.CheckPanels
import P30.CheckLine
import P30.CheckWaste
import P30.Finish

/-! Closing the four finite balances invokes the original start partition
and the original infinite extension. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

theorem inlet_correct {b : Slab} (h : inlet b) : pins b = listed initialPorts := by
  rw [←show Slab.mk b.len b.fst b.snd = b from rfl,unpack_listed,h]
  rfl

theorem last_room : Certified (signal finishPort - pins outlet) := by
  rw [outlet,pins_one (by decide) (by decide),←listed_one]
  apply plain (port_possible _ _)
  intro b hb
  apply out_port
  have le {a c : Side} {x : ℝ} (h : a.Holds x) (h1 : c.lo≤a.lo) (h2 : a.hi≤c.hi) :
      c.Holds x := ⟨(Nat.cast_le.mpr h1).trans h.1,h.2.trans (Nat.cast_le.mpr h2)⟩
  exact ⟨le hb.1 (by decide) (by decide),le hb.2 (by decide) (by decide)⟩

theorem end_single {x : ℕ} (h : x<R) : ends (Slab.one 1 x) = endpoint x := by
  unfold ends Slab.one Slab.eval block
  simp only [sum_range_one,signEnd,cell,pow_zero,Nat.div_one,Nat.mod_eq_of_lt h]

theorem limit {d : Deck} {r s z : ℕ} (hv : d.valid) (hz : d.closed z = true)
    (hr : 100*r≤Q) (hs : 1000*s≤6*Q) : rent r s + d.cost ≤ limits := by
  intro i
  match i with
  | 0 =>
    have h : 100*(r:ℝ) ≤ Q := by exact_mod_cast hr
    change (r:ℝ)/Q+((0:ℕ):ℝ)/Q ≤ 0.010
    rw [Nat.cast_zero,zero_div,add_zero,div_le_iff₀ Q_real_pos]
    linarith
  | 1 =>
    have h : 1000*(s:ℝ) ≤ 6*(Q:ℝ) := by exact_mod_cast hs
    change (s:ℝ)/Q+((0:ℕ):ℝ)/Q ≤ 0.006
    rw [Nat.cast_zero,zero_div,add_zero,div_le_iff₀ Q_real_pos]
    linarith
  | j+2 =>
    change norm (j+J) 0 + norm (j+J) (d.widthAt (j+J)) ≤ 0.87
    rw [show norm (j+J) 0 = 0 by simp [norm],zero_add]
    exact d.bound hv hz _ (Nat.le_add_left ..)

theorem complete {w : Sheet} {b : Slab} {d : Deck} {z : ℕ}
    (valid : w.Valid) (init : inlet b) (deck : d.valid) (closed : d.closed z = true)
    (space : pins w.dst + pins b = pins w.src + pins outlet)
    (number : ends w.beginAt + ends stopMark = ends w.endAt + ends firstMark)
    (plus : bills w.plus + bills d.start = 0)
    (minus : bills w.minus + bills d.stop = 0)
    (total : 100*w.costR≤Q ∧ 1000*w.costS≤6*Q) : HarmonicPacking.UnitSquareQuestion := by
  apply finish _ (limit deck closed total.1 total.2)
  rw [inlet_correct init] at space
  rw [stopMark,firstMark,end_single (by decide),end_single (by decide)] at number
  have a : pins w.dst - pins w.src + (signal finishPort - pins outlet) =
      signal finishPort - listed initialPorts := by
    have he : pins w.dst - pins w.src = pins outlet - listed initialPorts :=
      sub_eq_sub_iff_add_eq_add.mpr (space.trans (add_comm ..))
    rw [he]
    abel
  have c : ends w.beginAt - ends w.endAt = endpoint 2000 - endpoint M := by
    exact sub_eq_sub_iff_add_eq_add.mpr (number.trans (add_comm ..))
  have h : bills w.plus - bills w.minus = fee d.cost := by
    rw [←d.charge deck,eq_neg_of_add_eq_zero_left plus,eq_neg_of_add_eq_zero_left minus]
    abel
  have g := Certified.add valid last_room
  unfold Sheet.entry at g
  rw [goal,fee_add,←a,←c,←h]
  unfold billed at g
  convert g using 1
  abel
#print axioms complete
end P30

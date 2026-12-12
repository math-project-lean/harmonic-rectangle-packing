import HR.Shape
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
Shared constants and half-open intervals of the extension construction.
Label n has width 1/n and height 1/(n+1); all tail labels are positive.
-/
noncomputable section
namespace HR
open Finset

def J : ℕ := 45000
def M : ℕ := 2^33
def J₀ : ℕ := 44981
def T : ℝ := 1 / (2:ℝ)^33
def B : ℝ := (J:ℝ)^3 / (2:ℝ)^33
def b (j : ℕ) : ℝ := B/(j:ℝ)^3
def InBin (j : ℕ) (h : ℝ) : Prop := b (j+1) < h ∧ h ≤ b j

open Classical in
def bin (h : ℝ) : ℕ := sInf {j : ℕ | b (j+1) < h}

def first (k : ℕ) : ℕ := max M ((k^3*M+J^3-1)/J^3 - 1)
def labels (k : ℕ) : Finset ℕ := Ico (first k) (first (k+1))
def choices (j : ℕ) : Finset ℕ := Ico (first (j+4)) (first (j+20))
def eligible (j k : ℕ) : Prop := j+4 ≤ k ∧ k ≤ j+19

def q : ℕ → ℕ
  | 0 => J₀
  | i+1 => (102*q i+99)/100

def phase (i : ℕ) : Finset ℕ := Ico (q i) (q (i+1))
def qTop (i : ℕ) : ℝ := b (q i)
def z (l : ℕ) := b l
def x (l : ℕ) := b (l+16)
def L (l : ℕ) : ℝ := 48 / ((l:ℝ)+15)
def window (l : ℕ) := Ico l (l+16)
def weight (l : ℕ) (r : Box) : ℝ :=
  if bin r.h ∈ window l then (bin r.h : ℝ) * r.w / 48 else 0
def load (l : ℕ) (S : Multiset Box) : ℝ := (S.map (weight l)).sum
def Row (r : Box) := 0 < r.h ∧ r.h ≤ r.w ∧ r.h ≤ T
def quota (r : Box) : ℕ := ⌊r.w / r.h⌋₊
def above (H : ℝ) (n : ℕ) : Box := ⟨(tile n).w,H-(tile n).h⟩

theorem J_pos : 0 < J := by decide
theorem J₀_pos : 0 < J₀ := by decide
theorem M_pos : 0 < M := by decide
theorem castM : (M:ℝ) = (2:ℝ)^33 := by norm_num [M]
theorem B_pos : 0 < B := by norm_num [B,J]
theorem T_pos : 0 < T := by norm_num [T]
theorem b_pos {j : ℕ} (hj : 0<j) : 0 < b j :=
  div_pos B_pos (by positivity)
theorem b_J : b J = T := by norm_num [b,B,J,T]
theorem L_pos (l : ℕ) : 0 < L l := by unfold L; positivity

theorem b_anti {i j : ℕ} (hi : 0 < i) (h : i≤j) : b j ≤ b i := by
  unfold b
  exact div_le_div_of_nonneg_left B_pos.le (by positivity)
    (by gcongr)
theorem b_strict {i j : ℕ} (hi : 0 < i) (h : i<j) : b j < b i := by
  unfold b
  exact div_lt_div_of_pos_left B_pos (by positivity)
    (by gcongr)

theorem has_bin_below (h : ℝ) (hp : 0<h) : ∃ j : ℕ, b (j+1) < h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/h)
  have hn' := (div_lt_iff₀ hp).mp hn
  have hlt : (n:ℝ) < ((↑(n+1:ℕ):ℝ))^3 := by
    push_cast
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  refine ⟨n, (div_lt_iff₀ (by positivity : 0 < ((↑(n+1:ℕ):ℝ))^3)).mpr ?_⟩
  exact hn'.trans (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt hp)

theorem bin_lower {h : ℝ} (hp : 0<h) : b (bin h+1) < h :=
  Nat.sInf_mem (s:={j : ℕ | b (j+1)<h}) (has_bin_below h hp)

theorem le_bin {h : ℝ} {j : ℕ} (hp : 0<h) (hh : h ≤ b j) : j ≤ bin h := by
  by_contra! e
  exact (bin_lower hp).not_ge (hh.trans (b_anti (Nat.succ_pos _) e))

theorem bin_lt {h : ℝ} {j : ℕ} (hj : 0<j) (hh : b j < h) : bin h < j := by
  cases j with
  | zero => omega
  | succ j =>
    exact Nat.lt_succ_of_le (Nat.sInf_le (s:={k : ℕ | b (k+1)<h}) (m:=j) hh)

theorem bin_spec {h : ℝ} (hp : 0<h) (ht : h ≤ T) : InBin (bin h) h := by
  have hj : J ≤ bin h := le_bin hp (by rwa [b_J])
  exact ⟨bin_lower hp, le_of_not_gt fun e =>
    lt_irrefl _ (bin_lt (J_pos.trans_le hj) e)⟩

theorem InBin.index {h : ℝ} {j : ℕ} (hh : InBin j h) : bin h = j :=
  le_antisymm (Nat.le_of_lt_succ (bin_lt (Nat.succ_pos j) hh.1))
    (le_bin ((b_pos (Nat.succ_pos j)).trans hh.1) hh.2)

theorem Row.index {r : Box} (h : Row r) : J ≤ bin r.h :=
  le_bin h.1 (by rw [b_J]; exact h.2.2)
theorem Row.height {r : Box} (h : Row r) : InBin (bin r.h) r.h := bin_spec h.1 h.2.2

@[simp] theorem load_zero (l : ℕ) : load l 0 = 0 := by simp [load]
@[simp] theorem load_one (l : ℕ) (r : Box) : load l {r} = weight l r := by simp [load]
@[simp] theorem load_add (l : ℕ) (R S : Multiset Box) :
    load l (R+S) = load l R + load l S := by simp [load]
@[simp] theorem load_cons (l : ℕ) (r : Box) (R : Multiset Box) :
    load l (r ::ₘ R) = weight l r + load l R := by simp [load]

end HR


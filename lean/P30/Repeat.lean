import P30.Masks
import P30.Table

/-! Columns with a common number of rows can be verified together. We
repeat each vector by doubling, and enumerate all indices by column. -/
namespace P30
open Finset
variable {n k b i j x d : ℕ} {f : ℕ → ℕ}

def copies (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let y := copies n x k
    cat (n*2^k) y y

theorem cell_copies (h : Rep n x f) (hi : i<n) (hj : j<2^k) :
    cell (copies n x k) (i+j*n) = f i := by
  induction k generalizing j with
  | zero =>
    have : j=0 := by rw [pow_zero] at hj;omega
    simpa [copies,this] using h i hi
  | succ k ih =>
    rw [copies]
    by_cases hlt : j<2^k
    · rw [cat_low _ (show i+j*n < n*2^k by
        have he := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at he
        rw [mul_comm n];omega)]
      exact ih hlt
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
      have e : z < 2^k := by rw [pow_succ] at hj;omega
      rw [hz,add_mul,mul_comm (2^k),add_left_comm,cat_high]
      exact ih e

def columnIds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cat (n*k) (columnIds n k) (repeatN n k)

theorem cell_columnIds (hi : i<n) (hj : j<k) (hk : k ≤ R) :
    cell (columnIds n k) (i+j*n) = j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [columnIds]
    by_cases h : j<k
    · have he := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at he
      rw [cat_low _ (show i+j*n < n*k by rw [mul_comm n];omega)]
      exact ih h (by omega)
    · rw [show j=k by omega,add_comm,mul_comm k,cat_high]
      exact rep_repeat n hk _ hi

theorem idx (hi : i<n) (hj : j<k) : i+j*n < n*k := by
  have he := Nat.mul_le_mul_right n hj
  rw [Nat.succ_mul] at he
  rw [mul_comm n];omega

namespace Vec
def repeatCols (v : Vec n b) (k : ℕ) : Vec (n*k) b :=
  let u := copies n v.word (k.log2+1)
  have h (a) (ha : a<n*k) : a%n<n ∧ a/n<k := by
    have hn := Nat.pos_of_mul_pos_right (by omega : 0<n*k)
    exact ⟨Nat.mod_lt _ hn,(Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm];assumption)⟩
  ⟨trim (n*k) u,fun a => v.read (a%n),by
    apply (trim_rep _ _).ext
    intro a ha
    obtain ⟨h1,h2⟩ := h _ ha
    have e := cell_copies v.rep h1 (h2.trans Nat.lt_log2_self)
    rw [Nat.mod_add_div'] at e;exact e,
    fun a ha => v.bound _ (h a ha).1⟩

theorem repeat_read (v : Vec n b) (hi : i<n) (j k) :
    (v.repeatCols k).read (i+j*n) = v.read i := by
  change v.read ((i+j*n)%n) = _
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

def coords (n k b : ℕ) (hb : b≤bits := by decide) :=
  col (n*k) (columnIds n k) 0 b (by omega)
theorem coords_read (hi : i<n) (hj : j<k) (hb : b≤bits) (hk : k≤2^b) :
    (coords n k b hb).read (i+j*n) = j := by
  change readAt _ _ _ = _
  rw [cell_columnIds hi hj (hk.trans (Nat.pow_le_pow_right Nat.zero_lt_two hb)),
    readAt,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (hj.trans_le hk)]

def widen (v : Vec n b) (m : ℕ) (h : b ≤ m := by decide) : Vec n m :=
  ⟨v.word,v.read,v.rep,fun i hi =>
    (v.bound i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)⟩
end Vec

theorem columns_sum {α : Type*} [AddCommMonoid α] (n k : ℕ) (v : ℕ → α) :
    ∑ i ∈ range n, ∑ j ∈ range k, v (i+j*n) = ∑ a ∈ range (n*k), v a := by
  rw [sum_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
    simp only [mul_comm k n,add_comm (n*k)]

end P30

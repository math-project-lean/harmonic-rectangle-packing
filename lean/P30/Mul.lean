import P30.Word

/-! Simultaneous products. One multiplier bit from each 128-bit cell is
broadcast only into the low bits of that cell. No assumption on the
high part of the packed words is needed. -/
namespace P30
variable {n i k u x y z : ℕ} {f g : ℕ → ℕ}

def ones (n : ℕ) : ℕ := ((1 <<< (bits*n))-1) / (R-1)
def repeatN (n c : ℕ) := ones n * c
private theorem ones_eq (n : ℕ) : ones n = (R^n-1) / (R-1) := by
  simp only [ones, Nat.shiftLeft_eq, one_mul, pow_mul,R]
private theorem ones_next (n : ℕ) : ones (n+1) = 1+R*ones n := by
  have h1 : 1 < R := Rlarge
  have hp : 1 ≤ R^n := pow_pos Rpos _
  have hd : 0 < R-1 := by omega
  have hs : R^n - 1 = (R-1)*ones n := by
    have aux : ∀ t : ℕ, R-1 ∣ R^t - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hgt : 1 ≤ R^t := pow_pos Rpos _
        have hgt' := Nat.mul_le_mul_left R hgt
        have he : R^(t+1) - 1 = R-1 + R * (R^t - 1) := by
          rw [pow_succ',Nat.mul_sub,Nat.mul_one]; omega
        rw [he]; obtain ⟨d, hd⟩ := ih; exact ⟨1+R*d, by rw [hd]; ring⟩
    rw [ones_eq, Nat.mul_div_cancel' (aux n)]
  have ht : R^(n+1)-1 = (R-1) * (1+R*ones n) := by
    rw [Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (R-1), ←hs, Nat.mul_sub, Nat.mul_one, pow_succ,
        Nat.mul_comm (R^n)]
    have := Nat.mul_le_mul_left R hp
    omega
  rw [ones_eq (n+1), ht, Nat.mul_div_cancel_left _ hd]

theorem rep_ones (n : ℕ) : Rep n (ones n) (fun _ => 1) := by
  intro i hi
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_next]
    have lt : 1 < R := Rlarge
    cases i with
    | zero => simp [cell, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    | succ i =>
      have hi' : i < n := by omega
      rw [cell, pow_succ', ←Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ Rpos,
          Nat.div_eq_of_lt lt, Nat.zero_add]
      exact ih i hi'

theorem rep_repeat (n : ℕ) (h : u < R) : Rep n (repeatN n u) (fun _ => u) := by
  simpa only [repeatN,one_mul] using (rep_ones n).scale u (by intros; simpa using h)

theorem Rep.lowbit (u : Rep n y g) (k : ℕ) (hk : k < bits) :
    Rep n ((y >>> k) &&& ones n) (fun i => g i / 2^k % 2) := by
  intro i hi
  change cell _ i = g i / 2^k % 2
  have hd : 2 ∣ 2^bits := by exact dvd_pow_self _ (by decide : bits ≠ 0)
  rw [cell_and,rep_ones n _ hi, Nat.and_one_is_mod,←u i hi,cell_pow,cell_pow,
    Nat.mod_mod_of_dvd _ hd,← Nat.shiftRight_add, Nat.add_comm k, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ k]
  have hd' : 2^k * 2 ∣ 2^bits := by
    rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hk
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd']

/-- Bitwise mask with b low ones when the given multiplier bit is one. -/
def spread (b a : ℕ) := (a <<< b) - a

theorem Rep.spread (u : Rep n x f) (b : ℕ) (hb : b < bits) (h : ∀ i < n, f i ≤ 1) :
    Rep n (P30.spread b x) (fun i => f i * (2^b-1)) := by
  have hp : 1 ≤ 2^b := by exact Nat.two_pow_pos _
  have hc : ∀ i < n, f i * 2^b < R := by
    intro i hi
    have hlt : 2^b < R := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
    exact (Nat.mul_le_mul_right _ (h i hi)).trans_lt (by simpa using hlt)
  rw [P30.spread,Nat.shiftLeft_eq]
  have h' := (u.scale _ hc).sub u (Nat.le_mul_of_pos_right x hp)
    (fun i _ => Nat.le_mul_of_pos_right _ hp)
  exact h'.ext fun i _ => by simp only [Nat.mul_sub,Nat.mul_one]

def productAux (mask a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,b =>
    let choose := spread 127 (b &&& mask) &&& a
    choose + (productAux mask a k (b >>> 1) <<< 1)

def product (n a b : ℕ) := productAux (ones n) a 64 b

private theorem select_one (a b : ℕ) (ha : a < 2^127) (hb : b ≤ 1) :
    b*(2^127-1) &&& a = a*b := by
  rcases show b = 0 ∨ b = 1 by omega with h | h
  · simp [h]
  · rw [h,one_mul,Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow ha,mul_one]

theorem prodAux_valid (u : Rep n x f) (v : Rep n y g) (hf : ∀ i < n, f i < 2^127)
    (hfg : ∀ i < n, f i * g i < R) (k d : ℕ) (hk : k+d ≤ 127) :
    Rep n (productAux (ones n) x k (y >>> d))
      (fun i => f i * ((g i / 2^d) % 2^k)) := by
  induction k generalizing d with
  | zero => simpa [Nat.mod_one,productAux] using Rep.zero n
  | succ k ih =>
    have low := v.lowbit d (by unfold bits; omega)
    have sel := (low.spread 127 (by decide) (fun i _ => Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0<2)))).band u
    have sel' : Rep n (spread 127 ((y >>> d) &&& ones n) &&& x)
        (fun i => f i * (g i / 2^d % 2)) :=
      sel.ext fun i hi => select_one _ _ (hf i hi) (by have := Nat.mod_lt (g i / 2^d) (by decide : 0<2); omega)
    have range (i : ℕ) (hi : i < n) : f i * (g i / 2^d % 2^(k+1)) < R := by
      exact (Nat.mul_le_mul_left _ ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))).trans_lt (hfg i hi)
    have split (i : ℕ) :
        f i*(g i / 2^d % 2) + f i*(g i / 2^(d+1) % 2^k) * 2 =
        f i * (g i / 2^d % 2^(k+1)) := by
      rw [pow_succ 2 d,← Nat.div_div_eq_div_mul, pow_succ' 2 k, Nat.mod_mul (a:=2) (b:=2^k)]
      ring
    have small (i : ℕ) (hi : i < n) :
        f i * (g i / 2^d % 2) + f i * (g i / 2^(d+1) % 2^k) * 2 < R := by
      rw [split]; exact range i hi
    have step := (ih (d+1) (by omega)).scale 2
      (fun i hi => (Nat.le_add_left _ _).trans_lt (small i hi))
    rw [productAux, ← Nat.shiftRight_add, Nat.shiftLeft_eq,pow_one]
    exact (sel'.add step small).ext fun i _ => split i

theorem Rep.product (u : Rep n x f) (v : Rep n y g) (hf : ∀ i < n, f i < 2^64)
    (hg : ∀ i < n, g i < 2^64) : Rep n (P30.product n x y) (fun i => f i * g i) := by
  apply (prodAux_valid u v (fun i hi => (hf i hi).trans (by decide : 2^64 < 2^127))
    (fun i hi => (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) (hg i hi)).trans_le (by decide))
    64 0 (by decide)).ext
  intro i hi
  simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (hg i hi)]

#print axioms Rep.product
end P30


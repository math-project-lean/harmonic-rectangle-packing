import P30.Mul

/-! Check all bounds on a family of independent integer expressions by
examining the high bit of every digit. -/
namespace P30

def high : ℕ := 2^127
def cap (n b x : ℕ) := x &&& repeatN n (2^b-1)
def checkLE (n a b : ℕ) : Bool :=
  let t := repeatN n high
  let c := t+b
  Nat.ble a c && Nat.beq ((c-a) &&& t) t

variable {n x y b c : ℕ} {f g : ℕ → ℕ}
theorem cap_rep (n x : ℕ) (hb : b < bits) :
    Rep n (cap n b x) (fun i => cell x i % 2^b) := by
  have hlt : 2^b < R := Nat.pow_lt_pow_right (by decide : 1<2) hb
  apply ((Rep.id n x).band (rep_repeat n ((Nat.sub_le (2^b) 1).trans_lt hlt))).ext
  intro i _; exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem cap_lt (x i b : ℕ) : cell x i % 2^b < 2^b := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Rep.check (a : Rep n x f) (b' : Rep n y g)
    (hx : ∀ i < n, f i < high) (hy : ∀ i < n, g i < high)
    (ok : checkLE n x y = true) : ∀ i < n, f i ≤ g i := by
  simp only [checkLE, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  have ht := rep_repeat n (by decide : high < R)
  have hh : R = high+high := by decide
  have S := (ht.add b' (fun i hi => by rw [hh]; exact Nat.add_lt_add_left (hy i hi) _)).sub a
    ok.1 (fun i hi => (hx i hi).le.trans (Nat.le_add_right _ _))
  intro i hi
  have h := (S.band ht) i hi
  rw [ok.2,ht i hi] at h
  have l := h.le.trans Nat.and_le_left
  dsimp at l
  have p : 0 < high := by decide
  omega

/-- The lower 64 bits of each cell. -/
def val (x i : ℕ) := cell x i % 2^64
def parse (n x : ℕ) := cap n 64 x
theorem val_lt (x i : ℕ) : val x i < 2^64 := cap_lt x i _
theorem parsed (n x : ℕ) : Rep n (parse n x) (val x) := cap_rep n x (by decide)

def smallProduct (n a b : ℕ) := product n (parse n a) (parse n b)
theorem rep_mul (n a b : ℕ) :
    Rep n (smallProduct n a b) (fun i => val a i * val b i) :=
  (parsed n a).product (parsed n b) (fun i _ => val_lt _ i) (fun i _ => val_lt _ i)

/-- A 64-bit word is a witness to a lower bound on reciprocal length. -/
def recipLow (n d a b : ℕ) : Bool :=
  checkLE n (productAux (ones n) (parse n b) 34 (cap n 34 a)) (repeatN n d)

theorem Rep.mul_short (u : Rep n x f) (v : Rep n y g) (hf : ∀ i < n, f i < 2^64)
    (hg : ∀ i < n, g i < 2^b) (hb : b ≤ 64) :
    Rep n (productAux (ones n) x b y) (fun i => f i * g i) := by
  apply (prodAux_valid u v (fun i hi => (hf i hi).trans (by decide : 2^64 < 2^127))
    (fun i hi => (Nat.mul_lt_mul_of_lt_of_lt (hf i hi) ((hg i hi).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) hb))).trans_le (by decide))
    b 0 (by omega)).ext
  intro i hi
  simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (hg i hi)]

def num (x i : ℕ) := cell x i % 2^34
theorem num_lt (x i : ℕ) : num x i < 2^34 := cap_lt x i _
theorem num_rep (n x : ℕ) : Rep n (cap n 34 x) (num x) := cap_rep n x (by decide)
theorem small_of_mul {a b : ℕ} (ha : a < 2^64) (hb : b < 2^34) :
    a * b < high := (Nat.mul_lt_mul_of_lt_of_lt ha hb).trans (by decide)

theorem recipLow_sound {n d a b : ℕ} (hd : d < high) (ok : recipLow n d a b = true) :
    ∀ i < n, val b i * num a i ≤ d := by
  have h := (parsed n b).mul_short (num_rep n a) (fun i _ => val_lt b i)
    (fun i _ => num_lt a i) (by decide)
  exact h.check (rep_repeat n (hd.trans (by decide : high < R)))
    (fun i _ => small_of_mul (val_lt b i) (num_lt a i)) (fun _ _ => hd) ok

#print axioms recipLow_sound
end P30


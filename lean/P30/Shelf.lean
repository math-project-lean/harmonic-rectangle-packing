import P30.Compare
import P30.Secant

/-! Verifying many real shelves in a single kernel check. -/

namespace P30
variable {n x y b c t : ℕ} {f g : ℕ → ℕ}
def fld (x t b i : ℕ) := cell (x >>> t) i % 2^b
def fields (n x t b : ℕ) := cap n b (x >>> t)
theorem fld_rep (n x t : ℕ) (hb : b < bits) :
    Rep n (fields n x t b) (fld x t b) := cap_rep _ _ hb
theorem fld_lt (x t b i : ℕ) : fld x t b i < 2^b := cap_lt _ _ _

def times (n b x y : ℕ) := productAux (ones n) x b y

theorem Rep.times (u : Rep n x f) (v : Rep n y g) (hf : ∀ i < n, f i < high)
    (hg : ∀ i < n, g i < 2^b) (hfg : ∀ i < n, f i * g i < high)
    (hb : b ≤ 127) : Rep n (P30.times n b x y) (fun i => f i * g i) := by
  apply (prodAux_valid u v hf (fun i hi => (hfg i hi).trans (by decide : high < R))
    b 0 (by omega)).ext
  intro i hi
  simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (hg i hi)]

def D : ℕ := 2^64
def first (x i : ℕ) := fld x 0 33 i + 1
def count (x i : ℕ) := fld x 33 23 i + 1
def last (x i : ℕ) := first x i + fld x 33 23 i
def bottom (x i : ℕ) := fld x 56 59 i
def left (y i : ℕ) := fld y 0 60 i

def shelves (n x y : ℕ) : Bool :=
  let a := fields n x 0 33 + ones n
  let k := fields n x 33 23
  let b := a+k
  let h := fields n x 56 59
  let w := fields n y 0 60
  let s := times n 24 (a+b) (k+ones n) * D
  let z := times n 34 (times n 34 (w*2) a) b
  checkLE n b (repeatN n (2^33)) &&
  checkLE n (repeatN n D) (times n 34 h (a+ones n)) &&
    checkLE n s z

private theorem first_bound (x i : ℕ) : first x i < 2^34 := by
  unfold first
  have := fld_lt x 0 33 i
  omega
private theorem last_bound (x i : ℕ) : last x i < 2^34 := by
  unfold last first
  have := fld_lt x 0 33 i
  have := fld_lt x 33 23 i
  omega
private theorem count_bound (x i : ℕ) : count x i < 2^24 := by
  unfold count
  have := fld_lt x 33 23 i
  omega

theorem shelves_sound (ok : shelves n x y = true) :
    ∀ i < n,
      D * count x i * (first x i + (first x i + count x i - 1)) ≤
          left y i * 2 * first x i * (first x i + count x i - 1) ∧
      D ≤ bottom x i * (first x i + 1) := by
  have ha (i) : first x i < 2^34 := first_bound x i
  have hp (i) : first x i + 1 < 2^34 := by
    unfold first; have := fld_lt x 0 33 i; omega
  have hm (i) : count x i < 2^24 := count_bound x i
  have hb (i) : last x i < 2^34 := last_bound x i
  have hc (i) : first x i + last x i < 2^35 :=
    (Nat.add_lt_add (ha i) (hb i)).trans_le (by decide)
  have hh (i) : bottom x i < 2^59 := fld_lt _ _ _ i
  have hw (i) : left y i * 2 < 2^61 :=
    (Nat.mul_lt_mul_of_pos_right (fld_lt y 0 60 i) (by decide : 0 < 2)).trans_le (by decide)
  have hw' (i) : left y i * 2 * first x i < 2^94 := by
    have ha' : first x i ≤ 2^33 := by unfold first; have := fld_lt x 0 33 i; omega
    exact (Nat.mul_lt_mul_of_lt_of_le (hw i) ha' (by decide)).trans_le (by decide)
  have hcm (i) : (first x i + last x i) * count x i < 2^59 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hc i) (hm i)).trans_le (by decide)
  have hs (i) : (first x i + last x i) * count x i * D < high :=
    (Nat.mul_lt_mul_of_pos_right (hcm i) (by decide : 0 < D)).trans_le (by decide)
  have hhp (i) : bottom x i * (first x i + 1) < high :=
    (Nat.mul_lt_mul_of_lt_of_lt (hh i) (hp i)).trans (by decide)
  have hR : high < R := by decide
  have a : Rep n (fields n x 0 33 + ones n) (first x) :=
    (fld_rep n x 0 (by decide : 33 < bits)).add (rep_ones n) (fun i _ => (ha i).trans (by decide))
  have k := fld_rep n x 33 (by decide : 23 < bits)
  have b' : Rep n (fields n x 0 33 + ones n + fields n x 33 23) (last x) :=
    a.add k (fun i _ => (hb i).trans (by decide))
  have m : Rep n (fields n x 33 23 + ones n) (count x) :=
    k.add (rep_ones n) (fun i _ => (hm i).trans (by decide))
  have h : Rep n (fields n x 56 59) (bottom x) := fld_rep n x 56 (by decide)
  have w : Rep n (fields n y 0 60) (left y) := fld_rep n y 0 (by decide)
  have z1 := (w.scale 2 (fun i _ => (hw i).trans (by decide))).times a
    (fun i _ => (hw i).trans (by decide)) (fun i _ => ha i)
    (fun i _ => (hw' i).trans (by decide)) (by decide)
  simp only [shelves,Bool.and_eq_true] at ok
  have hb' := b'.check (rep_repeat n (by decide : 2^33 < R))
    (fun i _ => (hb i).trans (by decide)) (fun _ _ => by decide) ok.1.1
  have hz (i) (hi : i < n) : left y i * 2 * first x i * last x i < high :=
    (Nat.mul_lt_mul_of_lt_of_le (hw' i) (hb' i hi) (by decide)).trans_le (by decide)
  have z := z1.times b' (fun i _ => (hw' i).trans (by decide)) (fun i _ => hb i)
    hz (by decide)
  have cm := (a.add b' (fun i _ => (hc i).trans (by decide))).times m
    (fun i _ => (hc i).trans (by decide)) (fun i _ => hm i)
    (fun i _ => (hcm i).trans (by decide)) (by decide)
  have s := cm.scale D (fun i _ => (hs i).trans hR)
  have h1 := h.times (a.add (rep_ones n) (fun i _ => (hp i).trans (by decide)))
    (fun i _ => (hh i).trans (by decide)) (fun i _ => hp i)
    (fun i _ => hhp i) (by decide)
  intro i hi
  refine ⟨?_, (rep_repeat n (by decide : D < R)).check h1 (fun _ _ => by decide)
    (fun j _ => hhp j) ok.1.2 i hi⟩
  have L := s.check z (fun j _ => hs j) hz ok.2 i hi
  rw [show first x i + count x i - 1 = last x i by unfold last count;omega]
  convert L using 1
  ring

open HR
theorem shelves_part (ok : shelves n x y = true) (i : ℕ) (hi : i < n) (p : HR.Box)
    (hw : (left y i:ℝ) ≤ D * p.w) (hh : (bottom x i:ℝ) ≤ D * p.h) :
    Part {p} (pieces (first x i) (count x i) + gaps (first x i) (count x i) p.h +
      {tail (first x i) (count x i) p}) := by
  obtain ⟨w,h⟩ := shelves_sound ok i hi
  exact place_shelf (Nat.succ_pos _) (Nat.succ_pos _) (by decide : 0 < D) hw hh w h

#print axioms shelves_part
end P30

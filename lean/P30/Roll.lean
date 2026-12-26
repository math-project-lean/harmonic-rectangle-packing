import P30.Aggregate

/-! Scan the ordered subtotals with three nonnegative coordinates.
The first and third coordinates return to zero. The middle one may
have a nonzero final value, which cancels in every later window. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def cumU (z : ℕ) := readAt z 0 34
def cumK (z : ℕ) := readAt z 34 49
def cumC (z : ℕ) := readAt z 83 45

def lead (j x : ℕ) : ℝ :=
  (cumU x:ℝ)*scale - (cumK x:ℝ)*scale + (cumC x:ℝ)*heightAt j
def lag (j x : ℕ) : ℝ :=
  (cumK x:ℝ)*scale - (cumC x:ℝ)*heightAt (j+16)

structure Movement (j a b x y : ℕ) : Prop where
  pos : slot a = j
  neg : slot b = j
  closeA : mark a = 1
  closeB : mark b = 1
  sumU : cumU x + whole a = cumU y + whole b
  sumK : cumK x + tip a = cumK y + tip b
  sumC : cumC x + slope a = cumC y + slope b

def portion (a b l : ℕ) :=
  beam (slot a) (whole a) (tip a) (slope a) l -
  beam (slot b) (whole b) (tip b) (slope b) l

theorem Movement.difference {j a b x y : ℕ} (h : Movement j a b x y) (l) :
    portion a b l =
      (if j < l then lead l y - lead l x else 0) +
      (if j < l+16 then lag l y - lag l x else 0) := by
  have hu : (whole a:ℝ) - whole b = cumU y - (cumU x:ℝ) := by
    have h' : (cumU x:ℝ)+whole a = cumU y+(whole b:ℝ) := by exact_mod_cast h.sumU
    linarith
  have hk : (tip a:ℝ) - tip b = cumK y - (cumK x:ℝ) := by
    have h' : (cumK x:ℝ)+tip a = cumK y+(tip b:ℝ) := by exact_mod_cast h.sumK
    linarith
  have hc : (slope a:ℝ) - slope b = cumC y - (cumC x:ℝ) := by
    have h' : (cumC x:ℝ)+slope a = cumC y+(slope b:ℝ) := by exact_mod_cast h.sumC
    linarith
  simp only [portion,beam,h.pos,h.neg,Nat.cast_mul,lead,lag]
  rw [show (whole a:ℝ) = whole b+(cumU y:ℝ)-cumU x by linarith,
    show (tip a:ℝ) = tip b+(cumK y:ℝ)-cumK x by linarith,
    show (slope a:ℝ) = slope b+(cumC y:ℝ)-cumC x by linarith]
  split_ifs <;> first | omega | ring

structure Deck where
  n : ℕ
  base : ℕ
  p : ℕ
  q : ℕ
  state : ℕ

namespace Deck
variable (d : Deck)
def valid :=
  ∀ i < d.n, Movement (d.base+i) (cell d.p i) (cell d.q i) (cell d.state i)
      (cell d.state (i+1)) ∧
    norm (d.base+i) (lead (d.base+i) (cell d.state i) +
      lag (d.base+i) (cell d.state (i+16))) ≤ 0.87

def join (e : Deck) : Deck :=
  ⟨d.n+e.n,d.base,cat d.n d.p e.p,cat d.n d.q e.q,cat d.n d.state e.state⟩

def capIn := trim 16 d.state
def capOut := trim 16 (down d.state d.n)
def start := Slab.one d.n d.p
def stop := Slab.one d.n d.q

def chain (e : Deck) :=
  Nat.beq (d.base+d.n) e.base && Nat.beq d.capOut e.capIn

theorem valid_join {a b : Deck} (ha : a.valid) (hb : b.valid)
    (he : a.chain b = true) : (a.join b).valid := by
  simp only [chain,capIn,capOut,Bool.and_eq_true,Nat.beq_eq] at he
  have overlap (i) (hi : i<a.n+16) :
      cell (cat a.n a.state b.state) i = cell a.state i := by
    by_cases h : i<a.n
    · exact cat_low _ h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [hk,cat_high,←(trim_rep 16 b.state k (by omega)),← he.2,
        trim_rep _ _ k (by omega),cell_down,add_comm]
  intro i hi
  change i < a.n+b.n at hi
  simp only [join]
  by_cases h : i<a.n
  · rw [cat_low _ h,cat_low _ h,overlap _ (by omega),overlap _ (by omega),
      overlap _ (by omega)]
    exact ha _ h
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [hk,Nat.add_assoc a.n k 1,Nat.add_assoc a.n k 16,←Nat.add_assoc a.base,
      he.1,cat_high,cat_high,cat_high,cat_high,cat_high]
    exact hb k (by omega)

theorem start_join (a b : Deck) : bills (a.join b).start = bills a.start + bills b.start := by
  have h := Slab.eval_join signFee a.start b.start
  simpa only [bills,Slab.join,start,Slab.one,join,show cat a.n 0 0 = 0 by
    simp [cat,trim,up]] using h

theorem stop_join (a b : Deck) : bills (a.join b).stop = bills a.stop + bills b.stop := by
  have h := Slab.eval_join signFee a.stop b.stop
  simpa only [bills,Slab.join,stop,Slab.one,join,show cat a.n 0 0 = 0 by
    simp [cat,trim,up]] using h

def widthAt (j : ℕ) := ∑ i ∈ range d.n, portion (cell d.p i) (cell d.q i) j
def cost := rates 0 0 d.widthAt

theorem charge (h : d.valid) : bills d.stop - bills d.start = fee d.cost := by
  rw [start,stop,bills_def,bills_def,←sum_sub_distrib]
  funext t
  simp only [sum_apply,Pi.sub_apply,signFee]
  have q (i) (hi : i ∈ range d.n) : mark (cell d.q i) ≠ 0 := by
    rw [(h i (mem_range.mp hi)).1.closeB];decide
  have p (i) (hi : i ∈ range d.n) : mark (cell d.p i) ≠ 0 := by
    rw [(h i (mem_range.mp hi)).1.closeA];decide
  refine Eq.trans (b:=∑ i ∈ range d.n, (bareFee (cell d.p i) t - bareFee (cell d.q i) t))
    (sum_congr rfl fun i hi => ?_) ?_
  · rw [ite_eq_right (q i hi),ite_eq_right (p i hi)]
    simp [sub_eq_add_neg,add_comm]
  simp only [bareFee,beamFee,fee,cost,rates,widthAt]
  generalize t.coord = j
  match j with
  | 0 | 1 => simp [bill]
  | _+2 =>
    simp only [bill,portion,norm,← sub_div,← mul_sub,←sum_div,←mul_sum]

theorem amount (h : d.valid) (hb : d.base = J) (h0 : cell d.state 0 = 0) (t : ℕ) :
    d.widthAt (J+t) =
      lead (J+t) (cell d.state (min t d.n)) +
      lag (J+t) (cell d.state (min (t+16) d.n)) := by
  let l := J+t
  have eq (k) (hk : k≤d.n) :
      (∑ i ∈ range k, portion (cell d.p i) (cell d.q i) l) =
        lead l (cell d.state (min t k)) + lag l (cell d.state (min (t+16) k)) := by
    induction k with
    | zero =>
      simp [h0,lead,lag,cumU,cumK,cumC,readAt]
    | succ k ih =>
      rw [sum_range_succ,ih (by omega),(h k hk).1.difference,hb]
      dsimp only [l]
      by_cases h1 : k<t
      · rw [ite_eq_left (by omega : J+k<J+t),ite_eq_left (by omega : J+k<J+t+16),
          min_eq_right (by omega : k≤t),min_eq_right (by omega : k≤t+16),
          min_eq_right h1,min_eq_right (by omega : k+1≤t+16)]
        ring
      · rw [ite_eq_right (by omega : ¬J+k<J+t),min_eq_left (by omega : t≤k),
          min_eq_left (by omega : t≤k+1)]
        by_cases h2 : k<t+16
        · rw [ite_eq_left (by omega : J+k<J+t+16),min_eq_right (by omega : k≤t+16),
            min_eq_right h2]
          ring
        · rw [ite_eq_right (by omega : ¬J+k<J+t+16),min_eq_left (by omega : t+16≤k),
            min_eq_left (by omega : t+16≤k+1)]
          ring
  exact eq _ le_rfl

def closed (z : ℕ) :=
  Nat.beq d.base J && Nat.beq (trim 1 d.state) 0 && Nat.beq d.capOut (repeatN 16 z) &&
  Nat.beq (cumU z) 0 && Nat.beq (cumC z) 0 && Nat.blt z R

theorem bound {z} (h : d.valid) (hc : d.closed z = true) (l) (hl : J≤l) :
    norm l (d.widthAt l) ≤ 0.87 := by
  simp only [closed,capOut,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨hb,h0⟩,he⟩,hu⟩,hv⟩,hz⟩ := hc
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : cell d.state 0 = 0 := by
    rw [←trim_rep 1 _ 0 (by decide),h0];simp [cell]
  have endEq (i : ℕ) (h1 : d.n ≤ i) (h2 : i<d.n+16) : cell d.state i = z := by
    have ha := rep_repeat 16 hz (i-d.n) (by omega)
    rw [←he,trim_rep _ _ _ (by omega),cell_down,Nat.sub_add_cancel h1] at ha
    exact ha
  rw [d.amount h hb hi]
  by_cases ht : t<d.n
  · have e : cell d.state (min (t+16) d.n) = cell d.state (t+16) := by
      by_cases q : t+16≤d.n
      · rw [min_eq_left q]
      · rw [min_eq_right (by omega),endEq d.n le_rfl (by omega),endEq _ (by omega) (by omega)]
    rw [min_eq_left ht.le,e,←hb]
    exact (h t ht).2
  · rw [min_eq_right (by omega : d.n ≤ t),min_eq_right (by omega : d.n ≤ t+16),
      endEq d.n le_rfl (by omega)]
    simp [lead,lag,hu,hv,norm]
    norm_num
#print axioms bound
end Deck
end P30

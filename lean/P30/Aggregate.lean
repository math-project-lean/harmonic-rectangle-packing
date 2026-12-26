import P30.Masks
import P30.Table

/-! A group ends in a negative record. Verify that every marked position
has equal positive and negative prefixes in all three coordinates. The
key may change only after such a position. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

@[simp] theorem beamFee_zero (j) : beamFee j 0 0 0 = 0 := by
  funext t
  simp only [beamFee,fee,rates]
  generalize t.coord = i
  match i with
  | 0 | 1 | _+2 => simp [bill,norm,beam]

theorem beamFee_add (j u k c a d e : ℕ) :
    beamFee j (u+a) (k+d) (c+e) = beamFee j u k c + beamFee j a d e := by
  funext t
  simp only [Pi.add_apply,beamFee,fee,rates]
  generalize t.coord = i
  match i with
  | 0 | 1 => simp [bill]
  | _+2 => simp only [bill,norm,beam,Nat.add_mul,Nat.cast_add]; split_ifs <;> ring

namespace Grouped

def part (x : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, if mark (cell x j) = 0 then f (cell x j) else 0
def paid (x : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, if mark (cell x j) = 0 then 0 else f (cell x j)
def openFee (x j i : ℕ) : Entry :=
  beamFee j (part x whole i) (part x tip i) (part x slope i) -
  beamFee j (paid x whole i) (paid x tip i) (paid x slope i)

theorem advance (x i : ℕ) :
    openFee x (slot (cell x i)) i + signFee (cell x i) 0 =
    openFee x (slot (cell x i)) (i+1) := by
  simp only [signFee,bareFee,openFee,part,paid,sum_range_succ]
  split <;> simp only [add_zero,beamFee_add] <;> abel

variable {n x i : ℕ}
def clear (x : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  mark (cell x i) ≠ 0 → part x f (i+1) = paid x f (i+1)

set_option maxHeartbeats 800000 in
def check (n x p b : ℕ) (h : p+b≤bits := by decide) (h' : b+18<bits := by decide) :
    Guard n :=
  let m := Vec.col n x 127 1
  let v := Vec.col n x p b h
  let a := (v.keep m.flip (by omega)).scan 18 (by unfold bits at h';omega)
  let d := (v.keep m (by omega)).scan 18 (by unfold bits at h';omega)
  ((a.keep m h').eq (d.keep m h')).imply
    (fun i => n ≤ 2^18 → clear x (fun u => readAt u p b) i) (by
      intro i hi e hn hm
      change m.read i ≠ 0 at hm
      change (if m.read i = 0 then 0 else a.read i) =
             (if m.read i = 0 then 0 else d.read i) at e
      rw [ite_eq_right hm,ite_eq_right hm] at e
      dsimp only [a,d] at e
      rw [Vec.scan_read _ _ _ (hi.trans_le hn),Vec.scan_read _ _ _ (hi.trans_le hn)] at e
      refine Eq.trans ?_ e
      apply sum_congr rfl
      intro j _
      change (if m.read j = 0 then v.read j else 0) =
          (if (if m.read j = 0 then 1 else 0) = 0 then 0 else v.read j)
      split <;> simp)

def guard (n x : ℕ) : Guard n :=
  let p := Vec.col n x 0 19
  let q := Vec.col n (down x 1) 0 19
  let h := (Vec.col n x 127 1).flip
  ((p.keep h).eq (q.keep h)).imply
    (fun i => mark (cell x i) = 0 → slot (cell x i) = slot (cell x (i+1))) (by
      intro i _ e hm
      have hh : h.read i ≠ 0 := by
        change (if mark (cell x i) = 0 then 1 else 0) ≠ 0
        rw [ite_eq_left hm];decide
      change (if h.read i = 0 then 0 else p.read i) =
             (if h.read i = 0 then 0 else q.read i) at e
      rw [ite_eq_right hh,ite_eq_right hh] at e
      rw [← cell_down]
      exact e) ⊓ᵍ
  check n x 19 28 ⊓ᵍ check n x 47 41 ⊓ᵍ check n x 88 39

def test (n x : ℕ) :=
  Nat.ble n (2^18) && (guard n x).test &&
  Nat.beq ((down x (n-1) >>> 127) &&& 1) 1

private theorem closed (hn : n ≤ 2^18) (hg : (guard n x).test = true)
    (hi : i<n) (hm : mark (cell x i) ≠ 0) (j) : openFee x j (i+1) = 0 := by
  obtain ⟨_,u,k,c⟩ := (guard n x).sound hg _ hi
  have hu : part x whole (i+1) = paid x whole (i+1) := u hn hm
  have hk : part x tip (i+1) = paid x tip (i+1) := k hn hm
  have hc : part x slope (i+1) = paid x slope (i+1) := c hn hm
  rw [openFee,hu,hk,hc,sub_self]

private theorem mark_last (x n) :
    mark (cell x (n-1)) = (down x (n-1) >>> 127) &&& 1 := by
  have hx := (Rep.id 1 (down x (n-1))).shift (k:=127) (b:=1) (by decide) 0 (by decide)
  dsimp only at hx
  rw [cell_down,zero_add] at hx
  change cell (fields 1 (down x (n-1)) 127 1) 0 = mark (cell x (n-1)) at hx
  have e : repeatN 1 (2^1-1) = 1 := by decide
  rw [fields,cap,e,cell,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt (by decide : 1<R))] at hx
  exact hx.symm

theorem exact_sum (ok : test n x = true) : bills (.one n x) = 0 := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,←mark_last] at ok
  obtain ⟨⟨hn,hg⟩,hm⟩ := ok
  change n ≤ 2^18 at hn
  have loop (i) (hi : i≤n) :
      (∑ j ∈ range i, signFee (cell x j) 0) = openFee x (slot (cell x i)) i := by
    induction i with
    | zero => simp [openFee,part,paid]
    | succ i ih =>
      rw [sum_range_succ,ih (by omega),advance]
      by_cases h : mark (cell x i)=0
      · have eq : slot (cell x i) = slot (cell x (i+1)) :=
          ((guard n x).sound hg i hi).1 h
        rw [eq]
      · rw [closed hn hg hi h,closed hn hg hi h]
  rw [bills_def,loop n le_rfl]
  cases n with
  | zero => simp [openFee,part,paid]
  | succ n =>
    exact closed hn hg (Nat.lt_succ_self n)
      (by rw [show mark (cell x n) = 1 from hm];decide) _

#print axioms exact_sum
end Grouped
end P30

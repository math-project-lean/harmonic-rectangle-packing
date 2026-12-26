import P30.Slab

/-! Boolean selection and scans on packed arrays. -/
namespace P30
open Finset
namespace Vec
variable {n k b x : ℕ}

def keep (u : Vec n b) (a : Vec n 1) (h : b < bits := by decide) : Vec n b :=
  let f := fun i => if a.read i = 0 then 0 else u.read i
  have ha (i) (hi : i<n) : a.read i ≤ 1 := Nat.le_pred_of_lt (a.bound i hi)
  have h0 : Rep n (u.word &&& spread b a.word) f := by
    apply (u.rep.band (a.rep.spread b h ha)).ext
    intro i hi
    dsimp only [f]
    split
    next e => simp [e]
    next e =>
      have he : a.read i = 1 := by have := ha i hi;omega
      rw [he,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (u.bound i hi)]
  ⟨_,f,h0,fun i hi => by
    dsimp only [f]
    split
    · exact Nat.two_pow_pos b
    · exact u.bound i hi⟩

def flip (a : Vec n 1) : Vec n 1 :=
  let f := fun i => if a.read i = 0 then 1 else 0
  have h0 : Rep n (a.word ^^^ ones n) f := by
    apply (a.rep.bxor (rep_ones n)).ext
    intro i hi
    dsimp only [f]
    have h : a.read i ≤ 1 := Nat.le_pred_of_lt (a.bound i hi)
    rcases (by omega : a.read i = 0 ∨ a.read i = 1) with he|he <;> simp [he]
  ⟨_,f,h0,fun i _ => by dsimp [f];split <;> decide⟩

def scan (u : Vec n b) (k : ℕ) (hk : b+k≤128 := by decide) : Vec n (b+k) :=
  ⟨scanAux n k u.word,partialSum u.read k,u.rep.scan u.bound hk,by
    intro i hi
    let s := Ico (i+1-2^k) (i+1)
    have hc : s.card ≤ 2^k := by
      have := Nat.two_pow_pos k;simp only [s,Nat.card_Ico];omega
    have hn : s.Nonempty := ⟨i,mem_Ico.mpr ⟨by have := Nat.two_pow_pos k;omega,by omega⟩⟩
    have h : (∑ j ∈ s, u.read j) < ∑ _j ∈ s, 2^b :=
      sum_lt_sum_of_nonempty hn (fun j hj => u.bound j (by have := (mem_Ico.mp hj).2;omega))
    rw [sum_const,smul_eq_mul] at h
    rw [add_comm b,pow_add]
    exact h.trans_le (Nat.mul_le_mul_right _ hc)⟩

theorem scan_read (u : Vec n b) (hk : b+k≤128) (i : ℕ) (hi : i<2^k) :
    (u.scan k hk).read i = ∑ j ∈ range (i+1), u.read j := by
  change partialSum _ _ _ = _
  rw [partialSum,Nat.sub_eq_zero_of_le hi,Nat.Ico_zero_eq_range]

def step (u : Vec n b) (d : ℕ) : Vec n b :=
  let f := fun i => if i<d then 0 else u.read (i-d)
  have h : Rep n (trim n (up u.word d)) f := by
    apply (trim_rep n _).ext
    intro i hi
    dsimp only [f]
    split
    next h => exact cell_up_zero _ h
    next h => rw [cell_up _ (le_of_not_gt h)]; exact u.rep _ ((Nat.sub_le _ _).trans_lt hi)
  ⟨_,f,h,fun i hi => by
    dsimp only [f]
    split
    · exact Nat.two_pow_pos b
    · exact u.bound _ ((Nat.sub_le _ _).trans_lt hi)⟩

def drop (u : Vec n b) (d : ℕ) : Vec (n-d) b :=
  ⟨down u.word d,fun i => u.read (i+d),by
    intro i hi;rw [cell_down];exact u.rep _ (by omega),
    fun i hi => u.bound _ (by omega)⟩

def init (u : Vec n b) (d : ℕ) : Vec (n-d) b :=
  ⟨trim (n-d) u.word,u.read,(trim_rep _ _).ext (u.rep.restrict (Nat.sub_le _ _)),
    fun i hi => u.bound _ (by omega)⟩

end Vec
end P30

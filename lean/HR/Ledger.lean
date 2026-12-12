import HR.Terminal

noncomputable section
namespace HR.Fixed
open Finset

theorem accountScale_pos : 0 < (accountScale:ℝ) := by norm_num [accountScale]

theorem up_bound {x : ℝ} {n : ℕ} (h : (Q:ℝ)*x ≤ (n:ℝ)) :
    (accountScale:ℝ)*x ≤ (up n:ℝ) := by
  have hn : n ≤ 65536 * up n := by
    have hr := Nat.mod_lt (n+65535) (by decide : 0 < 65536)
    have he := Nat.mod_add_div (n+65535) 65536
    unfold up
    omega
  rw [show (Q:ℝ) = 65536*(accountScale:ℝ) by norm_num [Q,accountScale],mul_assoc] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 65536)
  exact h.trans (by exact_mod_cast hn)

namespace Tally

theorem score_eq (t : Tally) (l : ℕ) : t.score l = ∑ j ∈ window l, j*t.width j := by
  have aux : ∀ n, t.scoreN l n = ∑ j ∈ range n, (l+j)*t.width (l+j) := by
    intro n
    induction n with
    | zero => simp [scoreN]
    | succ n ih => rw [scoreN, sum_range_succ,ih]
  rw [score,aux,window,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

theorem score_ord (t : Tally) (u : Rect) (l j : ℕ) (hj : j < t.widths.size) :
    (t.ord u j).score l = t.score l + if j ∈ window l then j*up u.w.hi else 0 := by
  have aux (k : ℕ) : k*(t.ord u j).width k = k*t.width k + if j=k then k*up u.w.hi else 0 := by
    by_cases e : j=k
    · subst k
      simp [ord,width,hj,mul_add]
    · simp [ord,width,e]
  rw [score_eq,score_eq]
  simp_rw [aux]
  rw [sum_add_distrib, sum_ite_eq]

theorem score_aux (t : Tally) (u : Rect) (l : ℕ) : (t.aux u).score l = t.score l := by
  simp only [score_eq, width, aux]

theorem score_bound {t : Tally} (h : t.passes = true) (l : ℕ) :
    100*t.score l ≤ 87*48*accountScale := by
  by_cases h' : l < t.widths.size
  · simp only [passes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact h.2 l (List.mem_range.mpr h')
  have hz : t.score l = 0 := by
    rw [score_eq]
    apply sum_eq_zero
    intro j hj
    have hsize := (Nat.le_of_not_lt h').trans (mem_Ico.mp hj).1
    simp [width,Array.getElem?_eq_none hsize]
  rw [hz,mul_zero]
  exact Nat.zero_le _
end Tally

structure Credit (t : Tally) (A E : Multiset Box) : Prop where
  ord : ∀ r ∈ A, initialOrd r
  aux : ∀ e ∈ E, Row e
  load : ∀ l : ℕ, (accountScale:ℝ)*48 * HR.load l A ≤ (t.score l:ℝ)
  long : (accountScale:ℝ)*(longSum E + (A.map startR).sum) ≤ (t.r:ℝ)
  short : (accountScale:ℝ)*(shortSum E + (A.map startS).sum) ≤ (t.s:ℝ)

namespace Credit
variable {t : Tally} {A E : Multiset Box} {u : Rect} {r : Box}

theorem empty : Credit Tally.empty 0 0 := by
  constructor
  · simp
  · simp
  · intro l; rw [load_zero,mul_zero]; exact Nat.cast_nonneg _
  · simp [longSum,Tally.empty]
  · simp [shortSum,Tally.empty]

theorem add_ord (c : Credit t A E) (hu : u.Holds r) (hr : initialOrd r) {j : ℕ}
    (hj : j < t.widths.size) (he : bin r.h = j) :
    Credit (t.ord u j) (A+{r}) E := by
  have hlim := ordinary_bound hu hr.1 he
  constructor
  · simpa only [Multiset.mem_add, Multiset.mem_singleton, or_imp, forall_and, forall_eq]
      using And.intro c.ord hr
  · exact c.aux
  · intro l
    rw [load_add,load_one,mul_add,Tally.score_ord t u l j hj,Nat.cast_add]
    apply add_le_add (c.load l)
    rw [weight,he]
    split_ifs
    · rw [Nat.cast_mul]
      convert mul_le_mul_of_nonneg_left (up_bound hu.1.2) (Nat.cast_nonneg (α:=ℝ) j) using 1
      ring
    · simp
  · simp only [Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,Multiset.sum_singleton,
      ←add_assoc (longSum E),mul_add (accountScale:ℝ) (longSum E + _), Tally.ord,Nat.cast_add]
    exact add_le_add c.long (up_bound hlim.1)
  · simp only [Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,Multiset.sum_singleton,
      ←add_assoc (shortSum E),mul_add (accountScale:ℝ) (shortSum E + _), Tally.ord,Nat.cast_add]
    exact add_le_add c.short (up_bound hlim.2)

theorem add_aux (c : Credit t A E) (hu : u.Holds r) (hs : r.h ≤ r.w) :
    ∃ F, Part {r} F ∧ Credit (t.aux u) A (E+F) := by
  obtain ⟨F,hp,hf,hR,hS⟩ := auxiliary_bound hu hs
  refine ⟨F,hp,c.ord,?_,?_,?_,?_⟩
  · intro e he
    exact (Multiset.mem_add.mp he).elim (c.aux e) (hf e)
  · intro l; rw [Tally.score_aux]; exact c.load l
  · rw [show longSum (E+F) = longSum E + longSum F by simp [longSum],add_right_comm,
      mul_add (accountScale:ℝ) (longSum E + _)]
    simp only [Tally.aux, Nat.cast_add]
    exact add_le_add c.long (up_bound hR)
  · rw [show shortSum (E+F) = shortSum E + shortSum F by simp [shortSum], add_right_comm,
      mul_add (accountScale:ℝ) (shortSum E + _)]
    simp only [Tally.aux, Nat.cast_add]
    exact add_le_add c.short (up_bound hS)

theorem put (c : Credit t A E) (hu : u.Holds r) (hs : r.h ≤ r.w) :
    ∃ X Y, Part (A+E+{r}) (X+Y) ∧ Credit (t.put u) X Y := by
  have ha : ∃ X Y, Part (A+E+{r}) (X+Y) ∧ Credit (t.aux u) X Y := by
    obtain ⟨F,hp,hc⟩ := c.add_aux hu hs
    exact ⟨A,E+F,by rw [add_assoc]; exact (hp.extraLeft E).extraLeft A,hc⟩
  unfold Tally.put
  split
  · exact ha
  next h =>
    dsimp only
    split
    next hd =>
      obtain ⟨hc,ht⟩ := not_or.mp h
      obtain ⟨hj,hsz,hu',hl,_⟩ := hd
      obtain ⟨hr,he⟩ := ord_spec hu hs (lt_of_not_ge hc) (le_of_not_gt ht) hj hl hu'
      exact ⟨A+{r},E,Part.congr (add_right_comm A E {r}),c.add_ord hu hr hsz he⟩
    · exact ha

theorem finish (c : Credit t A E) (h : t.passes = true) {P : Box}
    (hp : ReservoirInput P) (hpck : Part {sq} (startTiles + {P} + A + E)) : Seed P A E := by
  have h' := h
  simp only [Tally.passes,Bool.and_eq_true,decide_eq_true_eq] at h'
  obtain ⟨hr,hs⟩ := h'.1
  refine ⟨hpck,hp,c.ord,?_,c.aux,?_,?_⟩
  · intro l _
    have hv : 100*(t.score l:ℝ) ≤ 87*48*(accountScale:ℝ) := by exact_mod_cast Tally.score_bound h l
    apply le_of_mul_le_mul_left _ (show 0 < (accountScale:ℝ)*48 by have := accountScale_pos; positivity)
    linarith only [c.load l,hv]
  · have hv : 100*(t.r:ℝ) ≤ (accountScale:ℝ) := by exact_mod_cast hr
    apply le_of_mul_le_mul_left _ accountScale_pos
    linarith only [c.long,hv]
  · have hv : 1000*(t.s:ℝ) ≤ 6*(accountScale:ℝ) := by exact_mod_cast hs
    apply le_of_mul_le_mul_left _ accountScale_pos
    linarith only [c.short,hv]

end Credit
end HR.Fixed

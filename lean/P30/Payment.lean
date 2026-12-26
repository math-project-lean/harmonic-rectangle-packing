import P30.Window

noncomputable section
namespace P30
open HR HR.Fixed Finset
variable {m w lo hi p q extra u k d c : ℕ} {g : ℕ → HR.Box}

private theorem startS_nonneg {r : HR.Box} (h : Row r) : 0 ≤ startS r := by
  have le : b (bin r.h+20) ≤ r.h :=
    (b_anti (Nat.succ_pos _) (show bin r.h+1 ≤ bin r.h+20 by omega)).trans h.height.1.le
  have hq : (quota r:ℝ)*r.h ≤ r.w := (le_div_iff₀ h.1).mp
    (Nat.floor_le (div_nonneg (h.1.le.trans h.2.1) h.1.le))
  exact le_min h.1.le (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le
    (Nat.cast_nonneg (quota r))).trans hq))

private theorem sum_nneg {A : Boxes} {f : HR.Box → ℝ}
    (h : ∀ x ∈ A, 0 ≤ f x) : 0 ≤ (A.map f).sum := by
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact h x hx

theorem Admissible.charge_nonneg {A E : Boxes} (h : Admissible A E) : 0 ≤ charge A E := by
  intro i
  match i with
  | 0 =>
    change 0 ≤ longSum E + (A.map startR).sum
    exact add_nonneg
      (sum_nneg fun r hr => (h.2 r hr).1.le.trans (h.2 r hr).2.1)
      (sum_nneg fun r hr => (h.1 r hr).1.1.le.trans (le_max_left _ _))
  | 1 =>
    change 0 ≤ shortSum E + (A.map startS).sum
    exact add_nonneg (sum_nneg fun r hr => (h.2 r hr).1.le)
      (sum_nneg fun r hr => startS_nonneg (h.1 r hr).1)
  | i+2 =>
    change 0 ≤ load (i+J) A
    apply sum_nneg
    intro r hr
    have hw := (h.1 r hr).1.1.le.trans (h.1 r hr).1.2.1
    unfold weight
    split <;> positivity

theorem Out.nonneg {B : Boxes} {V : Ports} {N : Labels} {c : Tax} (h : Out B V N c) :
    0 ≤ c := by
  obtain ⟨_,_,_,_,_,ha,hc⟩ := h
  exact ha.charge_nonneg.trans hc

theorem make {r : Rect} {V : Ports} {N : Labels} {c : Tax}
    (v : possible r) (h : ∀ i ∈ N, 0 < i)
    (op : ∀ b, r.Holds b → Out {b} V N c) : Certified (record {r} V N c) :=
  Certified.one ⟨r,V,N,c⟩ ⟨v,h,(op _ v).nonneg,op⟩

theorem Quote.out (h : Quote m w lo hi p q extra u k d c)
    (f : Within g m w lo hi) (s : Envelope m g u c) :
    Out (batch m g) 0 0 (rates (m*hi+extra) (m*hi) (strip p q u k d c)) := by
  refine ⟨0,batch m g,0,?_,.zero,?_,?_⟩
  · simpa using Part.refl (batch m g)
  · constructor
    · intro r hr
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hr
      exact (h.toBand.ord f (mem_range.mp (mem_val.mp hi))).1
    · simp
  · obtain ⟨h1,h2⟩ := h.toBand.ends f
    intro i
    match i with
    | 0 =>
      change longSum 0 + _ ≤ (↑(m*hi+extra:ℕ):ℝ)/Q
      simpa [longSum] using (le_div_iff₀' Q_real_pos).mpr h1
    | 1 =>
      change shortSum 0 + _ ≤ (↑(m*hi:ℕ):ℝ)/Q
      simpa [shortSum] using (le_div_iff₀' Q_real_pos).mpr h2
    | i+2 => exact h.load_le f s (Nat.le_add_left J i)

theorem out_tile (N : Labels) : Out (N.map HR.tile) 0 N 0 := by
  exact ⟨0,0,0,by simpa using Part.refl (N.map HR.tile),.zero,by simp [Admissible],by simp⟩

theorem out_port {r : Rect} {b : HR.Box} (h : r.Holds b) : Out {b} {r} 0 0 :=
  Out.id (.cons h .zero)

theorem out_ordered {a b : Side} {r : HR.Box} (ha : a.Holds r.h) (hb : b.Holds r.w) :
    Out {r} {Rect.ordered b a} 0 0 :=
  Out.before (Part.sort r) (out_port (Rect.ordered_holds hb ha))

def cutPay (p q u k d c : ℕ) : Tax :=
  rates 0 0 (strip p q (u*scale) (k*scale) (d*scale) c)

theorem rates_split (r s p q u k d c : ℕ) :
    rates r s (strip p q (u*scale) (k*scale) (d*scale) c) =
      rent r s + cutPay p q u k d c := by
  funext i
  match i with
  | 0 | 1 | _+2 => simp [rent,cutPay,rates,bill,norm]

@[simp] theorem rent_zero : rent 0 0 = 0 := by
  funext i
  match i with
  | 0 | 1 | _+2 => simp [rent,rates,bill,norm]

theorem rent_add (u v a b : ℕ) : rent (u+a) (v+b) = rent u v + rent a b := by
  funext i
  match i with
  | 0 | 1 | _+2 => simp [rent,rates,bill,norm,add_div]

theorem terminal (r : Rect) {k x : ℕ} (ok : possible r)
    (hp : r.h.hi ≤ k*ticks) (hcost : k*r.w.hi ≤ x) (hs : r.h.hi ≤ r.w.hi) :
    Certified (record {r} 0 0 (rent x r.h.hi)) := by
  apply make ok (by simp)
  intro b hb
  let t := Rect.ordered r.w r.h
  have ht : t.Holds b.sorted := Rect.ordered_holds hb.1 hb.2
  obtain ⟨E,p,hE,h1,h2⟩ := auxiliary_bound ht (min_le_max ..)
  have eh : t.h.hi = r.h.hi := min_eq_right hs
  have ew : t.w.hi = r.w.hi := max_eq_left hs
  have hk : HR.Fixed.pieces t ≤ k := by
    rw [HR.Fixed.pieces,eh,Nat.div_le_iff_le_mul_add_pred (by decide : 0<ticks)]
    have ht' : 0<ticks := by decide
    rw [Nat.mul_comm k] at hp
    omega
  refine ⟨0,0,E,?_,.zero,⟨by simp,hE⟩,?_⟩
  · simpa using (Part.sort b).trans p
  · intro i
    match i with
    | 0 =>
      have eq := (Nat.mul_le_mul_right t.w.hi hk).trans (ew.symm ▸ hcost)
      have he := (le_div_iff₀' Q_real_pos).mpr (h1.trans (Nat.cast_le.mpr eq))
      simpa [charge,bill,rent,rates] using he
    | 1 =>
      rw [eh] at h2
      simpa [charge,bill,rent,rates] using (le_div_iff₀' Q_real_pos).mpr h2
    | _+2 => simp [charge,bill,rent,rates,norm]
end P30

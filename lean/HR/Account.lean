import HR.FirstError
import HR.FreeAreaPools

/-! Finite tables kept at a planning boundary. A is the multiset of
all real slots requested to date. U is the outstanding part. -/
noncomputable section
namespace HR
open Finset

def decided (i : ℕ) := (range i).biUnion tilePhase

structure Account (i : ℕ) (A : Multiset Box) (U : Multiset Offer)
    (H : Multiset Hit) (S : Multiset Spare) : Prop where
  rows : ∀ r ∈ A, Row r ∧ phaseRank (bin r.h) < i
  capacity : ∀ n, pressure A n ≤ 0.98
  waiting : ∀ a ∈ U, a.1 ∈ A ∧ a.2 ∈ pools i ∧ a.2 ⊆ slotSet a.1
  valid : ∀ h ∈ H, h.2 ∈ slotSet h.1
  seats : H.map Prod.fst + U.map Prod.fst = A
  covered : H.map Prod.snd + S.map Prod.fst = (decided i).val
  count : ∀ g ∈ pools i, ∀ n ∈ g, (((U.map Prod.snd).count g:ℕ):ℝ) ≤
    pressure A n * (g.card:ℝ) + 4
  error : ∀ l, J ≤ l →
    (∑ m ∈ window l, (hitBill H m + spareBill S m + groupBill U m -
        baseBill (decided i) m - slotBill A m)) ≤ ∑ j ∈ range i, assignmentErr j l

theorem mem_decided {i n : ℕ} : n ∈ decided i ↔ M ≤ n ∧ phaseRank (tbin n) < i := by
  simp only [decided,mem_biUnion,mem_range,mem_tilePhase_iff]
  constructor
  · rintro ⟨j,hj,h,rfl⟩
    exact ⟨h,hj⟩
  · rintro ⟨hn,hi⟩
    exact ⟨_,hi,hn,rfl⟩

theorem decided_succ (i : ℕ) : decided (i+1) = decided i ∪ tilePhase i := by
  ext n
  simp only [mem_decided,mem_union,mem_tilePhase_iff]
  omega

theorem decided_disjoint (i : ℕ) : Disjoint (decided i) (tilePhase i) := by
  apply disjoint_left.mpr
  intro n hn hm
  exact (mem_decided.mp hn).2.ne (mem_tilePhase_iff.mp hm).2

theorem Account.empty : Account 0 0 0 0 0 := by
  constructor <;> simp [decided,pressure,slotBill,baseBill,hitBill,spareBill,groupBill] <;> norm_num

namespace Account
variable {i : ℕ} {A : Multiset Box} {U : Multiset Offer}
    {H : Multiset Hit} {S : Multiset Spare}

theorem hit_slot (c : Account i A U H S) {h : Hit} (hh : h ∈ H) : h.1 ∈ A := by
  rw [←c.seats]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hh))

theorem hit_label (c : Account i A U H S) {h : Hit} (hh : h ∈ H) : h.2 ∈ decided i := by
  rw [← Finset.mem_val,← c.covered]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hh))

theorem spare_label (c : Account i A U H S) {a : Spare} (ha : a ∈ S) : a.1 ∈ decided i := by
  rw [← Finset.mem_val,← c.covered]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ ha))

end Account
end HR

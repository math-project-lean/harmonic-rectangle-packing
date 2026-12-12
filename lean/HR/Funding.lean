import HR.History
import HR.SplitErrorOrdinary

/-! An end is charged once, when its parent row is filled. Pending split
rows retain a debit for this operation until that time. -/
noncomputable section
namespace HR
open Finset

def spentR (j : ℕ) (A G : Multiset Box) :=
  ((past j A).map startR).sum + ((past j G).map newR).sum
def spentS (j : ℕ) (A G : Multiset Box) :=
  ((past j A).map startS).sum + shortSum (past j G)

def Funds (k j : ℕ) (u v : ℝ) (A E₀ G D E : Multiset Box) : Prop :=
  ∀ l : ℕ, J ≤ l →
    load l D + debts l (future j D) + potentials l E ≤
      2.55*(longSum E₀ + spentR j A G + u) +
      1.90*(shortSum E₀ + spentS j A G + v) +
      ∑ i ∈ range k, splitErr i

def Born (k : ℕ) (r : Box) := Row r ∧ r.h ≤ 0.88 * qTop k
def Fresh (k : ℕ) (F : Multiset Box) := ∀ r ∈ F, Born k r

structure Quality (G : Multiset Box) : Prop where
  source : ∃ N : Multiset ℕ, N.Nodup ∧ Multiset.Rel Spawn N G
  load : ∀ l : ℕ, J ≤ l → HR.load l G ≤ 0.84

theorem Quality.rows {G : Multiset Box} (h : Quality G) : ∀ r ∈ G, Row r := by
  obtain ⟨N,hN,he⟩ := h.source
  clear h hN
  induction he with
  | zero => simp
  | cons hab _ ih =>
    intro r hr
    rcases Multiset.mem_cons.mp hr with e|hr
    · subst r; exact hab.2.1
    · exact ih r hr

end HR

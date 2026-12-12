import HR.Funding
import HR.ReservoirColumns

/-! Geometry, expenditure and planning are recorded at the same physical
cutoff j. The planning index i can advance without moving any tile. -/
noncomputable section
namespace HR

def floorPlan (A : Multiset Box) (j : ℕ) (H : Multiset Hit) (S : Multiset Spare)
    (D C E : Multiset Box) :=
  (played j H S).map tile + future j (allRows A (emitted j H S) D) + C + E

structure Book (P : Box) (A E₀ : Multiset Box) (k j i : ℕ)
    (U : Multiset Offer) (H : Multiset Hit) (S : Multiset Spare)
    (D C E : Multiset Box) : Prop where
  plan : Account i (slots (early i (allRows A (emitted j H S) D))) U H S
  splitRows : ∀ r ∈ D, Row r
  columns : Columns P j C
  roots : ∀ e ∈ E, Root k e
  balance : Funds k j (colR P j C) (colS P j C) A E₀ (emitted j H S) D E
  fit : Part {sq} (floorPlan A j H S D C E)

end HR

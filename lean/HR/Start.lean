import HR.Fixed
import HR.Partition
import HR.StartTrace

namespace HR.Start

open HR.Fixed

/-- The first box from seed.txt, with short side h and long side w. -/
def P : Rect := ofFloors reservoirFloor

/-- All other boxes from seed.txt in their certificate order. -/
def waiting : List Rect := waitingFloors.map ofFloors

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem denominator_pos : 0 < denominator := by decide +kernel

private theorem checkedCuts : trace.valid denominator ⟨denominator, denominator⟩ = true := by
  decide +kernel

private theorem checkedTiles : radix id 11 trace.tiles = List.range' 1 1999 := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem checkedFloors :
    (trace.orderedGaps denominator).map (fun g => g.size.floors denominator) =
      reservoirFloor :: waitingFloors := by
  apply beq_iff_eq.mp
  decide +kernel

/-- The first 1,999 harmonic rectangles and all 1,888 residual boxes
partition the unit square. -/
theorem start : ∃ (p : Box) (U : List Box),
    Part {sq} (((Finset.Ico 1 2000).val.map HR.tile) + {p} + (U : Multiset Box)) ∧
      P.Holds p ∧ List.Forall₂ Rect.Holds waiting U :=
  finish denominator_pos trace reservoirFloor waitingFloors checkedCuts checkedTiles checkedFloors

#print axioms start

end HR.Start

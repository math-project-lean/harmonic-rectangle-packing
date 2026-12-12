import HR.Execute
import HR.Input
import HR.Witness

/-! Observational driver. This program prints an execution record, not a theorem.
Every transition uses the same Frame.advance checked in the proof. -/
open HR.Fixed

private def report (f : Frame) (t0 : Nat) : IO UInt32 := do
  let okIdx := f.index == 2^33 && f.held.size == 0
  let okRes := reservoirTest f.reserve
  let t := f.store.done
  let peak := (List.range t.widths.size).foldl (fun a i => max a (t.score i)) 0
  IO.println s!"index {f.index} held {f.held.size}"
  IO.println s!"reserve {repr f.reserve}"
  IO.println s!"width score {peak}"
  IO.println s!"long {t.r} short {t.s}"
  IO.println s!"indices {okIdx} reservoir {okRes} tally {t.passes} elapsed_ms {(← IO.monoMsNow)-t0}"
  return if t.passes && okIdx && okRes then 0 else 4

private def walk (lim : Nat) (tab : Array Nat) (t0 : Nat) :
    List Instruction → Frame → Nat → IO UInt32
  | [], f, _ => report f t0
  | k :: ks, f, j => do
    if k.stop > lim then
      IO.println s!"Benchmark ended before grid {j}"
      return 0
    match Frame.advance tab f k with
    | none =>
      IO.println s!"failed before grid {j} {repr k}"
      return 2
    | some g =>
      IO.println s!"grid {j} index {g.index} held {g.held.size} R {g.store.tally.r} elapsed_ms {(← IO.monoMsNow)-t0}"
      (← IO.getStdout).flush
      walk lim tab t0 ks g (j+1)

def main (args : List String) : IO UInt32 := do
  let lim := ((args.headD "8589934592").toNat?).getD 8589934592
  let t0 ← IO.monoMsNow
  let tab := Witness.coeffs.toArray
  let init := Frame.start Input.P Input.waiting
  walk lim tab t0 Witness.commands init 1

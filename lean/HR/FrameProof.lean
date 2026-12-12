import HR.GridStep
import HR.FixedReservoir

/-! End-to-end soundness of the executable checker for arbitrary hints.
Only the initial placement and a successful Boolean evaluation are needed. -/
noncomputable section
namespace HR.Fixed

private theorem closed_row (t : Tray) : t.close.row = none := by
  rcases t with ⟨_,_,_|⟨u,d⟩⟩ <;> rfl

def Frame.Valid (f : Frame) : Prop :=
  1 ≤ f.index ∧ Prefix f.reserve f.index ⟨f.store,f.held,none⟩

theorem Frame.Valid.advance {tab : Array ℕ} {f g : Frame} {k : Instruction}
    (hf : f.Valid) (he : f.advance tab k = some g) : g.Valid := by
  unfold Frame.advance at he
  split at he
  next h =>
    let t := Tray.scan tab (k.stop - f.index) f.index ⟨f.store,f.held,none⟩
    have hnext : Prefix f.reserve k.stop t.close := by
      have hx := (Prefix.scan tab (k.stop - f.index) hf.1 hf.2).close
      rw [Nat.add_sub_of_le h] at hx
      exact hx
    have hr : Prefix f.reserve k.stop ⟨t.close.store,t.close.held,none⟩ := by
      rw [←closed_row t]; exact hnext
    dsimp only at he
    split at he
    · contradiction
    next b v p hx =>
      injection he with e
      subst g
      exact ⟨hf.1.trans h,gridStep_sound hr hx⟩
  · contradiction

theorem Frame.Valid.run {tab : Array ℕ} {f g : Frame} {ks : List Instruction}
    (hf : f.Valid) (he : Frame.run tab ks f = some g) : g.Valid := by
  induction ks generalizing f with
  | nil =>
    simp only [Frame.run,Option.some.injEq] at he
    rwa [← he]
  | cons k ks ih =>
    rw [Frame.run] at he
    split at he
    · contradiction
    next x hx => exact ih (hf.advance hx) he

theorem Frame.Valid.result {f : Frame} (hf : f.Valid) (he : f.accepts = true) :
    ∃ P A E, Seed P A E := by
  simp only [Frame.accepts,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨hn,hem⟩,hr⟩,ht⟩ := he
  obtain ⟨_,N,p,F,hN,hp,hf',hready⟩ := hf.2
  change N + (f.held.toList : Multiset ℕ) = _ at hN
  have hz : f.held.toList = [] := List.eq_nil_of_length_eq_zero
    (by simpa only [Array.length_toList] using hem)
  rw [hz,Multiset.coe_nil,add_zero] at hN
  have hidx : f.index = M := hn
  rw [hidx] at hN
  have hF : Ready f.store F := hready
  obtain ⟨A,E,hpart,hpass⟩ := hF.finish
  refine ⟨p.swap,A,E,hpass.finish ht (reservoirTest_sound hp hr) ?_⟩
  rw [hN] at hf'
  have hmove := hf'.trans (((Part.swap p).extraLeft _).parallel hpart)
  rw [add_assoc (startTiles+{p.swap}) A E]
  exact hmove

theorem replay_sound {P : Rect} {xs : List Rect} {tab : Array ℕ} {ks : List Instruction}
    (hstart : ∃ p : Box, ∃ U : List Box,
      Part {sq} ((Finset.Ico 1 2000).val.map tile + {p} + (U:Multiset Box)) ∧
      P.Holds p ∧ List.Forall₂ Rect.Holds xs U)
    (he : replay P xs tab ks = true) : ∃ p A E, Seed p A E := by
  obtain ⟨p,U,h,hp,hu⟩ := hstart
  have hin : (Frame.start P xs).Valid := ⟨by change 1 ≤ 2000; decide, Prefix.start h hp hu⟩
  unfold replay at he
  split at he
  next g hx => exact (hin.run hx).result he
  · contradiction

end HR.Fixed

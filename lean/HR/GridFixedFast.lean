import HR.GridFixed

namespace HR.GridFixed.Fast

open HR.Fixed

private theorem add_zero (a : Side) : a.add (Side.exact 0) = a := by
  cases a
  simp [Side.add, Side.exact]

private theorem zero_add (a : Side) : (Side.exact 0).add a = a := by
  cases a
  simp [Side.add, Side.exact]

private theorem add_assoc (a b d : Side) : (a.add b).add d = a.add (b.add d) := by
  simp [Side.add, Nat.add_assoc]

private theorem sumSides_zero (f : ℕ → Side) : sumSides f 0 = Side.exact 0 := rfl

private theorem sumSides_succ (f : ℕ → Side) (n : ℕ) :
    sumSides f (n + 1) = (sumSides f n).add (f n) := rfl

private theorem sumDown_eq (f : ℕ → Side) (n : ℕ) (s : Side) :
    sumDown f n s = (sumSides f n).add s := by
  induction n generalizing s with
  | zero => simp [sumDown, sumSides_zero, zero_add]
  | succ n ih => simp only [sumDown, sumSides_succ, ih, add_assoc]

theorem fit_sound {r c : ℕ} {labels : Array ℕ} {X Y : Side}
    (h : fit r c labels X Y = true)
    (hpos : ∀ n ∈ labels.toList, 0 < n) (horder : labels.toList.IsChain (· < ·)) :
    check r c labels X Y = true := by
  have hfit : 0 < r ∧ 0 < c ∧ labels.size = r * c ∧
      (sumDown (fun j => (Rect.tile (label r labels 0 j)).w) c (Side.exact 0)).hi ≤ X.lo ∧
      (sumDown (fun i => (Rect.tile (label r labels i 0)).h) r (Side.exact 0)).hi ≤ Y.lo :=
    of_decide_eq_true h
  rcases hfit with ⟨hr, hc, hlen, hw, hh⟩
  apply decide_eq_true
  refine ⟨hr, hc, hlen, List.all_eq_true.mpr (fun n hn => decide_eq_true (hpos n hn)), horder, ?_, ?_⟩
  · simpa only [sumDown_eq, add_zero, widthSum, Nat.zero_add, Nat.sub_zero] using hw
  · simpa only [sumDown_eq, add_zero, yCoord] using hh

private theorem sumSides_head (f : ℕ → Side) (n : ℕ) :
    sumSides f (n + 1) = (f 0).add (sumSides (fun k => f (k + 1)) n) := by
  induction n with
  | zero => simp [sumSides_zero, sumSides_succ, add_zero, zero_add]
  | succ n ih =>
    rw [sumSides_succ, ih, sumSides_succ, add_assoc]

private theorem xCoord_end (r c : ℕ) (labels : Array ℕ) (X : Side) (i : ℕ) :
    xCoord r c labels X i c = X := by
  cases X
  simp [xCoord, widthSum, sumSides_zero, Side.sub, Side.exact]

private theorem xCoord_step (r c : ℕ) (labels : Array ℕ) (X : Side) (i j : ℕ) (hj : j < c) :
    (xCoord r c labels X i (j + 1)).sub (Rect.tile (label r labels i j)).w =
      xCoord r c labels X i j := by
  have hn : c - j = (c - (j + 1)) + 1 := by omega
  have hw : widthSum r c labels i j =
      (Rect.tile (label r labels i j)).w.add (widthSum r c labels i (j + 1)) := by
    rw [widthSum, hn, sumSides_head]
    simp [widthSum, Nat.add_right_comm, Nat.add_assoc]
  rw [xCoord, xCoord, hw]
  simp [Side.sub, Side.add, Nat.sub_sub, Nat.add_comm]

private theorem yCoord_step (r : ℕ) (labels : Array ℕ) (i j : ℕ) :
    (yCoord r labels i j).add (Rect.tile (label r labels i j)).h = yCoord r labels (i + 1) j := rfl

private inductive Event where
  | interior (i j : ℕ)
  | left (i : ℕ)
  | top (j : ℕ)

private def denote (r c : ℕ) (labels : Array ℕ) (X Y : Side) : Event → Rect
  | .interior i j =>
    Rect.ordered ((xCoord r c labels X i j).sub (xCoord r c labels X (i - 1) j))
      ((yCoord r labels i (j - 1)).sub (yCoord r labels i j))
  | .left i =>
    Rect.ordered (xCoord r c labels X i 0)
      (if i + 1 = r then Y.sub (yCoord r labels i 0) else (Rect.tile (label r labels i 0)).h)
  | .top j =>
    Rect.ordered (Rect.tile (label r labels (r - 1) j)).w (Y.sub (yCoord r labels r j))

private def firstEvents (i j : ℕ) : List Event :=
  if j = 0 then [.left i] else if i = 0 then [] else [.interior i j]

private def topEvents (r i j : ℕ) : List Event :=
  if i + 1 = r then [.top j] else []

private def rowEvents (r i : ℕ) : ℕ → List Event
  | 0 => []
  | j + 1 => (firstEvents i j ++ topEvents r i j) ++ rowEvents r i j

private def rowSequence (r c : ℕ) : ℕ → ℕ → List Event
  | 0, _ => []
  | n + 1, i => rowEvents r i c ++ rowSequence r c n (i + 1)

private theorem read_set_same (a : Array Side) {j : ℕ} (h : j < a.size) (b : Side) :
    read (a.setIfInBounds j b) j = b := by
  simp [read, h]

private theorem read_set_other (a : Array Side) {j k : ℕ} (h : j ≠ k) (b : Side) :
    read (a.setIfInBounds j b) k = read a k := by
  simp [read, h]

/-- Columns below k retain the previous row, and columns from k onward hold the current row. -/
private structure RowInvariant (r c : ℕ) (labels : Array ℕ) (X : Side)
    (i k : ℕ) (xs ys : Array Side) : Prop where
  xSize : xs.size = c
  ySize : ys.size = c
  oldX : ∀ j < k, i ≠ 0 → read xs j = xCoord r c labels X (i - 1) j
  newX : ∀ j, k ≤ j → j < c → read xs j = xCoord r c labels X i j
  oldY : ∀ j < k, read ys j = yCoord r labels i j
  newY : ∀ j, k ≤ j → j < c → read ys j = yCoord r labels (i + 1) j

private theorem RowInvariant.advance {r c : ℕ} {labels : Array ℕ} {X : Side}
    {i j : ℕ} {xs ys : Array Side}
    (v : RowInvariant r c labels X i (j + 1) xs ys) (hj : j < c) :
    RowInvariant r c labels X i j
      (xs.setIfInBounds j (xCoord r c labels X i j))
      (ys.setIfInBounds j (yCoord r labels (i + 1) j)) := by
  refine ⟨by simpa using v.xSize, by simpa using v.ySize, ?_, ?_, ?_, ?_⟩
  · intro k hk hi
    rw [read_set_other _ (by omega)]
    exact v.oldX k (by omega) hi
  · intro k hjk hk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact read_set_same _ (v.xSize ▸ hj) _
    · rw [read_set_other _ hlt.ne]
      exact v.newX k hlt hk
  · intro k hk
    rw [read_set_other _ (by omega)]
    exact v.oldY k (by omega)
  · intro k hjk hk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact read_set_same _ (v.ySize ▸ hj) _
    · rw [read_set_other _ hlt.ne]
      exact v.newY k hlt hk

private theorem RowInvariant.next {r c : ℕ} {labels : Array ℕ} {X : Side}
    {i : ℕ} {xs ys : Array Side} (v : RowInvariant r c labels X i 0 xs ys) :
    RowInvariant r c labels X (i + 1) c xs ys := by
  refine ⟨v.xSize, v.ySize, ?_, ?_, ?_, ?_⟩
  · intro j hj _
    exact v.newX j (Nat.zero_le j) hj
  · intro j h₁ h₂
    omega
  · intro j hj
    exact v.newY j (Nat.zero_le j) hj
  · intro j h₁ h₂
    omega

private theorem initial (r c : ℕ) (labels : Array ℕ) (X : Side) :
    RowInvariant r c labels X 0 c (Array.replicate c X) (Array.replicate c (Side.exact 0)) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro j _ hn
    exact (hn rfl).elim
  · intro j h₁ h₂
    omega
  · intro j hj
    simp [read, hj, yCoord, sumSides_zero]
  · intro j h₁ h₂
    omega

private theorem emitRow_eq {α : Type} (step : α → Rect → α) (s : α)
    {r c : ℕ} {labels : Array ℕ} {X : Side} (Y : Side) {i j : ℕ} {xs ys : Array Side}
    (v : RowInvariant r c labels X i (j + 1) xs ys) :
    emitRow step s r i j (xCoord r c labels X i j) (read xs j) (read ys (j - 1))
      (read ys j) (Rect.tile (label r labels i j)).h Y =
      ((firstEvents i j).map (denote r c labels X Y)).foldl step s := by
  by_cases hj : j = 0
  · subst j
    simp [emitRow, firstEvents, denote, v.oldY 0 (by omega)]
  · by_cases hi : i = 0
    · simp [emitRow, firstEvents, hi, hj]
    · have hx := v.oldX j (by omega) hi
      have hy := v.oldY j (by omega)
      have hprev := v.oldY (j - 1) (by omega)
      simp [emitRow, firstEvents, denote, hi, hj, hx, hy, hprev]

private theorem emitTop_eq {α : Type} (step : α → Rect → α) (s : α)
    (r c : ℕ) (labels : Array ℕ) (X Y : Side) (i j : ℕ) :
    emitTop step s r i (Rect.tile (label r labels i j)).w (yCoord r labels (i + 1) j) Y =
      ((topEvents r i j).map (denote r c labels X Y)).foldl step s := by
  by_cases hi : i + 1 = r
  · have hrow : r - 1 = i := by omega
    simp [emitTop, topEvents, denote, hi, hrow]
  · simp [emitTop, topEvents, hi]

private theorem columns_spec {α : Type} (step : α → Rect → α)
    {r c : ℕ} {labels : Array ℕ} {X : Side} (Y : Side) (i n : ℕ)
    (s : α) (xs ys : Array Side) (hn : n ≤ c) (v : RowInvariant r c labels X i n xs ys) :
    let out := columns step r labels Y i n (xCoord r c labels X i n) s xs ys
    out.1 = ((rowEvents r i n).map (denote r c labels X Y)).foldl step s ∧
      RowInvariant r c labels X i 0 out.2.1 out.2.2 := by
  induction n generalizing s xs ys with
  | zero => exact ⟨rfl, v⟩
  | succ j ih =>
    have hj : j < c := hn
    have hstepX := xCoord_step r c labels X i j hj
    have hstepY :
        (read ys j).add (Rect.tile (label r labels i j)).h = yCoord r labels (i + 1) j := by
      rw [v.oldY j (Nat.lt_succ_self j), yCoord_step]
    have hv := v.advance hj
    let s₁ := ((firstEvents i j).map (denote r c labels X Y)).foldl step s
    let s₂ := ((topEvents r i j).map (denote r c labels X Y)).foldl step s₁
    have h := ih s₂ _ _ hj.le hv
    dsimp only
    rw [columns, hstepX, hstepY, emitRow_eq step s Y v, emitTop_eq step s₁ r c labels X Y i j]
    have hfold : ((rowEvents r i (j + 1)).map (denote r c labels X Y)).foldl step s =
        ((rowEvents r i j).map (denote r c labels X Y)).foldl step s₂ := by
      rw [rowEvents, List.map_append, List.map_append, List.foldl_append, List.foldl_append]
    rw [hfold]
    exact h

private theorem rows_spec {α : Type} (step : α → Rect → α)
    {r c : ℕ} {labels : Array ℕ} {X : Side} (Y : Side) (n i : ℕ)
    (s : α) (xs ys : Array Side) (v : RowInvariant r c labels X i c xs ys) :
    rows step r c labels X Y n i s xs ys =
      ((rowSequence r c n i).map (denote r c labels X Y)).foldl step s := by
  induction n generalizing i s xs ys with
  | zero => rfl
  | succ n ih =>
    have h := columns_spec step Y i c s xs ys le_rfl v
    rw [xCoord_end] at h
    rw [rows, rowSequence, List.map_append, List.foldl_append]
    let out := columns step r labels Y i c X s xs ys
    change rows step r c labels X Y n (i + 1) out.1 out.2.1 out.2.2 = _
    rw [ih (i + 1) out.1 out.2.1 out.2.2 h.2.next, h.1]

private theorem run_fold {α : Type} (step : α → Rect → α) (s : α)
    (r c : ℕ) (labels : Array ℕ) (X Y : Side) :
    run step s r c labels X Y =
      ((rowSequence r c r 0).map (denote r c labels X Y)).foldl step s :=
  rows_spec step Y r 0 s _ _ (initial r c labels X)


private def inCell (r i j : ℕ) : Event → Prop
  | .interior a b => a = i ∧ b = j ∧ 0 < i ∧ 0 < j
  | .left a => a = i ∧ j = 0
  | .top b => b = j ∧ i + 1 = r

private theorem cell_mem (r i j : ℕ) (e : Event) :
    e ∈ firstEvents i j ++ topEvents r i j ↔ inCell r i j e := by
  cases e <;> by_cases hj : j = 0 <;> by_cases hi : i = 0 <;> by_cases hr : i + 1 = r <;>
    simp [firstEvents, topEvents, inCell, hj, hi, hr, eq_comm] <;> omega

private theorem cell_nodup (r i j : ℕ) :
    (firstEvents i j ++ topEvents r i j).Nodup := by
  by_cases hr : i + 1 = r <;> simp only [topEvents, hr, ite_true, ite_false] <;>
    by_cases hj : j = 0 <;> by_cases hi : i = 0 <;> simp [firstEvents, hj, hi]

private def inRow (r i k : ℕ) : Event → Prop
  | .interior a b => a = i ∧ 0 < i ∧ 0 < b ∧ b < k
  | .left a => a = i ∧ 0 < k
  | .top b => i + 1 = r ∧ b < k

private theorem row_mem (r i k : ℕ) (e : Event) : e ∈ rowEvents r i k ↔ inRow r i k e := by
  induction k with
  | zero => cases e <;> simp [rowEvents, inRow]
  | succ k ih =>
    rw [rowEvents, List.mem_append, cell_mem, ih]
    cases e <;> simp only [inCell, inRow] <;> omega

private theorem row_nodup (r i k : ℕ) : (rowEvents r i k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [rowEvents, List.nodup_append]
    refine ⟨cell_nodup r i k, ih, ?_⟩
    intro a ha b hb he
    subst b
    rw [cell_mem] at ha
    rw [row_mem] at hb
    cases a <;> simp only [inCell, inRow] at ha hb <;> omega

private def inRows (r c i n : ℕ) : Event → Prop
  | .interior a b => i ≤ a ∧ a < i + n ∧ 0 < a ∧ 0 < b ∧ b < c
  | .left a => i ≤ a ∧ a < i + n ∧ 0 < c
  | .top b => i < r ∧ r ≤ i + n ∧ b < c

private theorem rows_mem (r c n i : ℕ) (e : Event) :
    e ∈ rowSequence r c n i ↔ inRows r c i n e := by
  induction n generalizing i with
  | zero => cases e <;> simp [rowSequence, inRows] <;> omega
  | succ n ih =>
    rw [rowSequence, List.mem_append, row_mem, ih]
    cases e <;> simp only [inRow, inRows] <;> omega

private theorem rows_nodup (r c n i : ℕ) : (rowSequence r c n i).Nodup := by
  induction n generalizing i with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [rowSequence, List.nodup_append]
    refine ⟨row_nodup r i c, ih (i + 1), ?_⟩
    intro a ha b hb he
    subst b
    rw [row_mem] at ha
    rw [rows_mem] at hb
    cases a <;> simp only [inRow, inRows] at ha hb <;> omega

private def canonical (r c : ℕ) : List Event :=
  List.ofFn (fun k : Fin ((r - 1) * (c - 1)) =>
    let p := finProdFinEquiv.symm k
    Event.interior (p.1.val + 1) (p.2.val + 1)) ++
      (List.ofFn (fun i : Fin r => Event.left i.val) ++ List.ofFn (fun j : Fin c => Event.top j.val))

private def inCanonical (r c : ℕ) : Event → Prop
  | .interior i j => 0 < i ∧ i < r ∧ 0 < j ∧ j < c
  | .left i => i < r
  | .top j => j < c

private theorem canonical_mem (r c : ℕ) (e : Event) :
    e ∈ canonical r c ↔ inCanonical r c e := by
  cases e with
  | interior i j =>
    have he : Event.interior i j ∈ canonical r c ↔
        ∃ k : Fin ((r - 1) * (c - 1)),
          (finProdFinEquiv.symm k).1.val + 1 = i ∧ (finProdFinEquiv.symm k).2.val + 1 = j := by
      simp only [canonical, List.mem_append, List.mem_ofFn, Event.interior.injEq,
        reduceCtorEq, exists_false, or_self, or_false]
    rw [he]
    constructor
    · rintro ⟨k, hi, hj⟩
      have ha := (finProdFinEquiv.symm k).1.isLt
      have hb := (finProdFinEquiv.symm k).2.isLt
      change 0 < i ∧ i < r ∧ 0 < j ∧ j < c
      omega
    · rintro ⟨hi, hir, hj, hjc⟩
      let a : Fin (r - 1) := ⟨i - 1, by omega⟩
      let b : Fin (c - 1) := ⟨j - 1, by omega⟩
      refine ⟨finProdFinEquiv (a, b), ?_⟩
      simp only [Equiv.symm_apply_apply]
      change i - 1 + 1 = i ∧ j - 1 + 1 = j
      omega
  | left i =>
    simp [canonical, inCanonical, List.mem_ofFn]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.isLt, fun h => ⟨⟨i, h⟩, rfl⟩⟩
  | top j =>
    simp [canonical, inCanonical, List.mem_ofFn]
    exact ⟨fun ⟨b, h⟩ => h ▸ b.isLt, fun h => ⟨⟨j, h⟩, rfl⟩⟩

private theorem canonical_nodup (r c : ℕ) : (canonical r c).Nodup := by
  simp only [canonical, List.nodup_append, List.nodup_ofFn]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b h
    obtain ⟨hi, hj⟩ := Event.interior.inj h
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro a b h
    exact Fin.ext (Event.left.inj h)
  · intro a b h
    exact Fin.ext (Event.top.inj h)
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    simp
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rcases List.mem_append.mp hb with hb | hb <;>
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb <;> simp

private theorem event_perm {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    (rowSequence r c r 0).Perm (canonical r c) := by
  apply (List.perm_ext_iff_of_nodup (rows_nodup r c r 0) (canonical_nodup r c)).mpr
  intro e
  rw [rows_mem, canonical_mem]
  cases e <;> simp only [inRows, inCanonical] <;> omega

private abbrev HoleIndex (r c : ℕ) :=
  Sum (Fin (r - 1) × Fin (c - 1)) (Sum (Fin r) (Fin c))

private def referenceIndices (r c : ℕ) : List (HoleIndex r c) :=
  List.ofFn (fun k : Fin ((r - 1) * (c - 1)) => .inl (finProdFinEquiv.symm k)) ++
    (List.ofFn (fun i : Fin r => .inr (.inl i)) ++ List.ofFn (fun j : Fin c => .inr (.inr j)))

private theorem canonical_holes (r c : ℕ) (labels : Array ℕ) (X Y : Side) :
    (canonical r c).map (denote r c labels X Y) = holes r c labels X Y := by
  change (canonical r c).map (denote r c labels X Y) = (referenceIndices r c).map _
  simp only [canonical, referenceIndices, List.map_append, List.map_ofFn, Function.comp_def]
  rfl

/-- Streaming evaluates exactly the same integer rectangles, with a traversal-dependent order. -/
theorem run_eq {α : Type} (step : α → Rect → α) (s : α)
    {r c : ℕ} {labels : Array ℕ} {X Y : Side} (h : check r c labels X Y = true) :
    ∃ zs : List Rect, zs.Perm (holes r c labels X Y) ∧
      run step s r c labels X Y = zs.foldl step s := by
  have hv : Check r c labels X Y := of_decide_eq_true h
  refine ⟨_, ?_, run_fold step s r c labels X Y⟩
  rw [← canonical_holes]
  exact (event_perm hv.1 hv.2.1).map (denote r c labels X Y)

end HR.GridFixed.Fast

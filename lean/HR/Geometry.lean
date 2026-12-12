import HR.Realization

/-! Equivalent statement with the literal numbering n = 1,2,... . -/
noncomputable section
namespace HarmonicPacking
open Set MeasureTheory

def closedBox (x y w h : ℝ) := Icc x (x+w) ×ˢ Icc y (y+h)

def GeometricConclusion : Prop :=
  ∃ x y w h : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n →
      ((w n = 1/(n:ℝ) ∧ h n = 1/((n:ℝ)+1)) ∨
       (w n = 1/((n:ℝ)+1) ∧ h n = 1/(n:ℝ))) ∧
       closedBox (x n) (y n) (w n) (h n) ⊆ square) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n →
      Disjoint (interior (closedBox (x m) (y m) (w m) (h m)))
               (interior (closedBox (x n) (y n) (w n) (h n)))) ∧
    volume (square \ ⋃ n : ℕ, ⋃ (_ : 1 ≤ n),
      interior (closedBox (x n) (y n) (w n) (h n))) = 0

theorem geometric_of_packing (h : UnitSquareQuestion) : GeometricConclusion := by
  obtain ⟨p,hp⟩ := h
  have hgeom := (geometric_iff p).mp hp
  refine ⟨fun n => (p (n-1)).x, fun n => (p (n-1)).y,
    fun n => width (n-1) (p (n-1)), fun n => height (n-1) (p (n-1)),
    ?_,?_,?_⟩
  · rintro (_|k) hk
    · omega
    refine ⟨?_,hgeom.1 k⟩
    have he : (k:ℝ)+2 = (k:ℝ)+1+1 := by ring
    simpa only [Nat.succ_sub_one,Nat.cast_succ,he] using dimensions k (p k)
  · intro m n hm hn hmn
    exact hgeom.2 (i:=m-1) (j:=n-1) (by omega)
  · apply measure_mono_null _ hp.uncovered_null
    rintro z ⟨hz,hz'⟩
    refine ⟨hz,fun hy => hz' ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i+1, mem_iUnion.mpr ⟨Nat.succ_pos i,hi⟩⟩

theorem packing_of_geometric (h : GeometricConclusion) : UnitSquareQuestion := by
  obtain ⟨x,y,w,hgt,hd,hsep,_⟩ := h
  have chooseTile (k : ℕ) : ∃ p : Placement,
      rectangle k p = closedBox (x (k+1)) (y (k+1)) (w (k+1)) (hgt (k+1)) := by
    have ha := (hd (k+1) (Nat.succ_pos k)).1
    have he : (k:ℝ)+1+1 = (k:ℝ)+2 := by ring
    simp only [Nat.cast_succ,he] at ha
    rcases ha with ⟨hw,hh⟩|⟨hw,hh⟩
    · refine ⟨⟨x (k+1),y (k+1),false⟩,?_⟩
      rw [hw,hh]; rfl
    · refine ⟨⟨x (k+1),y (k+1),true⟩,?_⟩
      rw [hw,hh]; rfl
  choose p hp using chooseTile
  refine ⟨p,(geometric_iff p).mpr ⟨fun i => ?_,?_⟩⟩
  · rw [hp]
    exact (hd _ (Nat.succ_pos i)).2
  · intro i j hij
    rw [hp,hp]
    exact hsep _ _ (Nat.succ_pos _) (Nat.succ_pos _) (by omega)

theorem unit_square_iff_geometric : UnitSquareQuestion ↔ GeometricConclusion :=
  ⟨geometric_of_packing, packing_of_geometric⟩

#print axioms unit_square_iff_geometric
end HarmonicPacking

import P30.Complete
import P30.Sent

/-! Exact matching of four networks and injection into the unbounded extension. -/
noncomputable section
namespace P30

theorem assembled {m : Mesh} {w : Sheet} {n : Counts} {k z : ℕ} {d : Deck} {b : Slab}
    (h : Sent m w origin n) (g : Priced m d n.plus n.minus k)
    (inb : inlet b) (out : Aligned signPort m.spaces.row n.src 1 (pins outlet))
    (inp : Aligned signPort m.spaces.col n.dst 1 (pins b))
    (fin : Aligned signEnd m.labels.row n.start 1 (ends stopMark))
    (beg : Aligned signEnd m.labels.col n.stop 1 (ends firstMark))
    (hp : Aligned signFee m.heads.col 0 m.heads.cols 0)
    (hn : Aligned signFee m.tails.col 0 m.tails.cols 0)
    (shape : SameSize m n k) (last : d.closed z = true)
    (total : 100*w.costR ≤ HR.Fixed.Q ∧ 1000*w.costS ≤ 6*HR.Fixed.Q) :
    HarmonicPacking.UnitSquareQuestion := by
  obtain ⟨a,c,e,f,u,v⟩ := shape
  obtain ⟨valid,src,dst,start,stop,left,right⟩ := h
  apply complete valid inb g.good last _ _ _ _ total
  · have hs : Aligned signPort m.spaces.row 0 m.spaces.rows (pins w.src+pins outlet) := by
      rw [a]; exact Aligned.add src (by rw [zero_add];exact out)
    have ht : Aligned signPort m.spaces.col 0 m.spaces.cols (pins w.dst+pins b) := by
      rw [c]; exact Aligned.add dst (by rw [zero_add];exact inp)
    exact (Aligned.all hs ht).symm
  · apply Aligned.all (a:=m.labels)
    · rw [e];exact Aligned.add start (by rw [zero_add];exact fin)
    · rw [f];exact Aligned.add stop (by rw [zero_add];exact beg)
  · apply Aligned.all (a:=m.heads) _ hp
    rw [u];exact Aligned.add left (by rw [zero_add];exact g.plus)
  · apply Aligned.all (a:=m.tails) _ hn
    rw [v];exact Aligned.add right (by rw [zero_add];exact g.minus)
#print axioms assembled
end P30

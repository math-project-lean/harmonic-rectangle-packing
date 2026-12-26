import P30.Roll
import P30.Binary

/-! A packet consists of a sheet and a consecutive interval in each
of the six streams. Empty intervals require an empty stream. -/
noncomputable section
namespace P30

structure Mesh where
  spaces : Network
  labels : Network
  heads : Network
  tails : Network

structure Counts where
  src : ℕ
  dst : ℕ
  start : ℕ
  stop : ℕ
  plus : ℕ
  minus : ℕ

def Counts.add (a b : Counts) : Counts :=
  ⟨a.src+b.src,a.dst+b.dst,a.start+b.start,a.stop+b.stop,a.plus+b.plus,a.minus+b.minus⟩
def origin : Counts := ⟨0,0,0,0,0,0⟩

structure Sent (m : Mesh) (s : Sheet) (i n : Counts) : Prop where
  good : s.Valid
  src : Lane.src.Agrees m.spaces.row i.src n.src s
  dst : Lane.dst.Agrees m.spaces.col i.dst n.dst s
  start : Lane.start.Agrees m.labels.row i.start n.start s
  stop : Lane.stop.Agrees m.labels.col i.stop n.stop s
  plus : Lane.plus.Agrees m.heads.row i.plus n.plus s
  minus : Lane.minus.Agrees m.tails.row i.minus n.minus s

theorem Sent.join {m : Mesh} {s t : Sheet} {i n k : Counts}
    (h : Sent m s i n) (g : Sent m t (i.add n) k) : Sent m (s.join t) i (n.add k) :=
  ⟨h.good.join g.good,Lane.src.merge h.src g.src,Lane.dst.merge h.dst g.dst,
    Lane.start.merge h.start g.start,Lane.stop.merge h.stop g.stop,
    Lane.plus.merge h.plus g.plus,Lane.minus.merge h.minus g.minus⟩

structure Priced (m : Mesh) (d : Deck) (a b n : ℕ) : Prop where
  good : d.valid
  plus : Aligned signFee m.heads.row a n (bills d.start)
  minus : Aligned signFee m.tails.row b n (bills d.stop)

theorem Priced.join {m : Mesh} {d e : Deck} {a b n k : ℕ}
    (h : Priced m d a b n) (g : Priced m e (a+n) (b+n) k)
    (he : d.chain e = true) : Priced m (d.join e) a b (n+k) := by
  refine ⟨Deck.valid_join h.good g.good he,?_,?_⟩
  · rw [Deck.start_join];exact h.plus.add g.plus
  · rw [Deck.stop_join];exact h.minus.add g.minus

def SameSize (m : Mesh) (n : Counts) (k : ℕ) :=
  m.spaces.rows = n.src+1 ∧ m.spaces.cols=n.dst+1 ∧
  m.labels.rows=n.start+1 ∧ m.labels.cols=n.stop+1 ∧
  m.heads.rows=n.plus+k ∧ m.tails.rows=n.minus+k

end P30

import HR.Scan
import HR.StoreProof

/-! Prefix invariant. The increasing holding list and the placed labels
make up exactly [1,n). Taking a strip changes the split between the two
but cannot introduce a new label. -/
noncomputable section
namespace HR.Fixed
open Finset

def Inventory (s : Store) (o : Option (Rect × ℕ)) (F : Multiset Box) : Prop :=
  match o with
  | none => Ready s F
  | some (u,_) => ∃ b G, u.Holds b ∧ Part F ({b} + G) ∧ Ready s G

def Prefix (P : Rect) (n : ℕ) (t : Tray) : Prop :=
  t.held.toList.Pairwise (· < ·) ∧
  ∃ (N : Multiset ℕ) (p : Box) (F : Multiset Box),
    N + (t.held.toList : Multiset ℕ) = (Ico 1 n).val ∧ P.Holds p ∧
    Part {sq} (N.map tile + {p} + F) ∧ Inventory t.store t.row F

namespace Prefix
variable {P : Rect} {n : ℕ} {s : Store} {p : Array ℕ} {t : Tray}

theorem start {U : List Box} {xs : List Rect} {b : Box}
    (h : Part {sq} ((Ico 1 n).val.map tile + {b} + (U : Multiset Box)))
    (hp : P.Holds b) (hu : List.Forall₂ Rect.Holds xs U) :
    Prefix P n (Tray.start xs) := by
  refine ⟨by simp [Tray.start], (Ico 1 n).val,b,(U:Multiset Box),by simp [Tray.start],hp,h,?_⟩
  change Ready (Store.empty.logList xs) _
  simpa only [zero_add] using Ready.empty.logList (forall₂_rel hu)

theorem held_mem (h : Prefix P n t) {m : ℕ} (hm : m ∈ t.held.toList) :
    1 ≤ m ∧ m < n := by
  obtain ⟨_,N,_,_,he,_⟩ := h
  have hx : m ∈ N + (t.held.toList : Multiset ℕ) := Multiset.mem_add.mpr (Or.inr hm)
  rw [he,mem_val] at hx
  exact mem_Ico.mp hx

theorem close (h : Prefix P n t) : Prefix P n t.close := by
  rcases t with ⟨s,p,_|⟨u,d⟩⟩
  · exact h
  obtain ⟨hs,N,b,F,he,hp,hg,hr⟩ := h
  change ∃ a G, u.Holds a ∧ Part F ({a} + G) ∧ Ready s G at hr
  obtain ⟨a,G,ha,hm,hq⟩ := hr
  refine ⟨hs,N,b,F,he,hp,hg,?_⟩
  change Ready (s.log u) F
  exact (hq.log ha).refine (by rwa [add_comm])

theorem takeRow {u : Rect} {a b : Heap} {v : Tally} (d : ℕ)
    (h : Prefix P n ⟨⟨.node u a b,v⟩,p,none⟩) :
    Prefix P n ⟨⟨a.merge b,v⟩,p,some (u,d)⟩ := by
  obtain ⟨hs,N,y,F,he,hp,hg,hr⟩ := h
  exact ⟨hs,N,y,F,he,hp,hg,Ready.release hr⟩

theorem interval (hn : 1 ≤ n) :
    (Ico 1 (n+1)).val = {n} + (Ico 1 n).val := by
  rw [Nat.Ico_succ_right_eq_insert_Ico hn,insert_val_of_notMem (by simp),
    Multiset.singleton_add]

theorem deferTile (hn : 1 ≤ n) (h : Prefix P n ⟨s,p,none⟩) :
    Prefix P (n+1) (Tray.deferTile s p n) := by
  have hh : ∀ m ∈ p.toList, m < n := fun _ hm => (h.held_mem hm).2
  obtain ⟨hs,N,y,F,he,hp,hg,hr⟩ := h
  refine ⟨?_,N,y,F,?_,hp,hg,hr⟩
  · change (p.push n).toList.Pairwise (· < ·)
    rw [Array.toList_push,List.pairwise_append]
    exact ⟨hs,by simp,fun m hm k hk => by simpa only [List.mem_singleton.mp hk] using hh m hm⟩
  · change N + ((p.push n).toList : Multiset ℕ) = _
    change N + (p.toList : Multiset ℕ) = _ at he
    rw [Array.toList_push, ← Multiset.coe_add,Multiset.coe_singleton,interval hn,←he]
    ac_rfl

private theorem putTile {u v : Rect} {r : Box} (hu : u.Holds r) (hv : v.Holds (tile n))
    (hh : v.h.hi ≤ u.h.lo) (hw : v.w.hi ≤ u.w.lo) :
    ∃ a b, (Rect.mk (u.h.sub v.h) v.w).Holds a ∧ (Rect.mk u.h (u.w.sub v.w)).Holds b ∧
      Part {r} ({tile n} + {a} + {b}) := by
  have ht := tile_good n
  have hp := Part.splitW r ht.1 (Side.le_of_holds hv.1 hu.1 hw)
  have hc := Part.splitH (⟨(tile n).w,r.h⟩:Box) ht.2 (Side.le_of_holds hv.2 hu.2 hh)
  exact ⟨⟨(tile n).w,r.h-(tile n).h⟩,⟨r.w-(tile n).w,r.h⟩,
    ⟨hv.1,Side.sub_holds_of_bounds hu.2 hv.2 hh⟩,
    ⟨Side.sub_holds_of_bounds hu.1 hv.1 hw,hu.2⟩,hp.trans (hc.extra _)⟩

theorem place {u v : Rect} {d : ℕ} (hn : 1 ≤ n)
    (h : Prefix P n ⟨s,p,some (u,d)⟩) (hv : v.Holds (tile n))
    (hh : v.h.hi ≤ u.h.lo) (hw : v.w.hi ≤ u.w.lo) :
    Prefix P (n+1) (Tray.place s p u v d) := by
  obtain ⟨hs,N,y,F,he,hp,hg,hr⟩ := h
  change ∃ r G, u.Holds r ∧ Part F ({r} + G) ∧ Ready s G at hr
  obtain ⟨r,G,hu,hm,hq⟩ := hr
  obtain ⟨a,b,ha,hb,hk⟩ := putTile hu hv hh hw
  refine ⟨hs,{n}+N,y,{b}+(G+{a}),?_,hp,?_,?_⟩
  · rw [interval hn,←he,add_assoc]; rfl
  · have st := hg.trans ((hm.trans (hk.extra G)).extraLeft _)
    refine st.trans (Part.congr ?_)
    rw [Multiset.map_add,Multiset.map_singleton]
    ac_rfl
  · change ∃ c L, (Rect.mk u.h (u.w.sub v.w)).Holds c ∧
      Part ({b}+(G+{a})) ({c}+L) ∧ Ready (s.log (Rect.mk (u.h.sub v.h) v.w)) L
    exact ⟨b,(G+{a} : Multiset Box),hb,Part.refl _,hq.log ha⟩

theorem fresh (tab : Array ℕ) (hn : 1 ≤ n) (h : Prefix P n ⟨s,p,none⟩) :
    Prefix P (n+1) (Tray.fresh tab s p n (Rect.tile n)) := by
  rcases s with ⟨_|⟨u,a,b⟩,v⟩
  · exact deferTile hn h
  simp only [Tray.fresh]
  split
  next hf =>
    exact place hn (takeRow _ h) (Rect.tile_holds hn)
      (le_trans (Nat.le_add_right _ _) hf.1) (le_trans (Nat.le_add_right _ _) hf.2)
  · exact deferTile hn h

theorem next (tab : Array ℕ) (hn : 1 ≤ n) (h : Prefix P n t) :
    Prefix P (n+1) (t.next tab n) := by
  rcases t with ⟨s,p,_|⟨u,d⟩⟩
  · exact fresh tab hn h
  simp only [Tray.next]
  split
  next hf => exact place hn h (Rect.tile_holds hn) hf.2 (le_trans (Nat.le_add_right _ _) hf.1)
  · exact fresh tab hn h.close

theorem scan (tab : Array ℕ) (m : ℕ) (hn : 1 ≤ n) (h : Prefix P n t) :
    Prefix P (n+m) (Tray.scan tab m n t) := by
  induction m generalizing n t with
  | zero => exact h
  | succ m ih =>
    rw [Tray.scan,show n+m.succ = n+1+m by omega]
    exact ih (by omega) (next tab hn h)

end Prefix
end HR.Fixed

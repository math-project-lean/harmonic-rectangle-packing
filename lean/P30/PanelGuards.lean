import P30.PanelData

noncomputable section
namespace P30.Fields
open HR HR.Fixed Finset
set_option maxHeartbeats 1800000
variable {n : ℕ} (p : Fields n)

def shortTop (j : Vec n 10) (h : Toll) : Guard n :=
  let o := Vec.num n 1
  let a := h.address n
  let b := (a.add p.r).sub o
  let tag := b.sub o
  let s := a.add b
  let u := (a.factor 2).mul b
  let R := p.r.factor Q
  let lo := h.lo n
  let hi := h.hi n
  (h.check (Toll.single n) ⊓ᵍ a.eq ((p.a.add (j.mul p.r)).add o) ⊓ᵍ
   ((R.mul s).add (lo.mul u)).le (p.y.mul u) ⊓ᵍ
   (p.y.mul s).le ((hi.mul s).add (p.r.factor (2*Q))) ⊓ᵍ hi.le p.v ⊓ᵍ
   (Vec.num n Q).le ((h.w n).mul tag) ⊓ᵍ (h.w n).le (h.unit n)).imply
    (fun i => (p.atRow i).SingleCheck (p.v.read i) (j.read i) (a.read i) (b.read i)
      ((h.w n).read i) (lo.read i) (hi.read i) ((h.extra n).read i)
      (cell h.t i) (cell h.z i)) (by
      intro i _ e
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := e
      have eu : u.read i = 2*a.read i*b.read i := by
        change a.read i*2*b.read i = _
        rw [mul_comm _ 2]
      change p.r.read i*Q*s.read i + lo.read i*u.read i ≤ p.y.read i*u.read i at h3
      change p.y.read i*s.read i ≤ hi.read i*s.read i + p.r.read i*(2*Q) at h4
      rw [mul_comm _ Q,eu] at h3
      rw [mul_comm _ (2*Q)] at h4
      exact ⟨h1,h2,rfl,h3,h4,h5,h6,h7⟩)

def rowMoment (i : Vec n 6) (A : Vec n 63) (L D : Vec n 46) : Guard n :=
  let o := Vec.num n 1
  let a := p.a.add i
  let b := a.add ((p.c.sub o).mul p.r)
  let s := a.add b
  let v := (p.r.mul p.r).mul ((p.c.mul p.c).sub o)
  let q := p.c.factor (2*Q)
  let w := (s.mul s).factor 3
  let d := (a.mul b).factor 12
  (o.le a ⊓ᵍ o.le p.c ⊓ᵍ (A.mul s).le q ⊓ᵍ q.le ((A.add o).mul s) ⊓ᵍ
    (w.mul L).le (A.mul v) ⊓ᵍ ((A.add o).mul v).le (d.mul D)).imply
    (fun k => MomentCheck (a.read k) (p.r.read k) (p.c.read k) (b.read k)
      (A.read k) (L.read k) (D.read k)) (by
      intro k _ h
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
      change A.read k*s.read k ≤ p.c.read k*(2*Q) at h3
      change p.c.read k*(2*Q) ≤ (A.read k+1)*s.read k at h4
      change s.read k*s.read k*3*L.read k ≤ A.read k*v.read k at h5
      change (A.read k+1)*v.read k ≤ a.read k*b.read k*12*D.read k at h6
      rw [mul_comm (p.c.read k)] at h3 h4
      rw [mul_comm _ (L.read k),mul_comm _ 3] at h5
      rw [mul_comm _ (D.read k),mul_comm _ 12,←mul_assoc 12] at h6
      exact ⟨h1,h2,rfl,h3,h4,by simp only [pow_two];exact h5,by simp only [pow_two];exact h6⟩)

def sideTest (i : Vec n 6) (h : Toll) (al dz : ℕ) : Guard n :=
  let A := Vec.col n al 0 63
  let L := Vec.col n al 63 46
  let D := Vec.col n dz 0 46
  let o := Vec.num n 1
  let lo := h.lo n
  let hi := h.hi n
  (h.check (Toll.single n) ⊓ᵍ p.rowMoment i A L D ⊓ᵍ
    (lo.add ((A.add o).add D)).le p.x ⊓ᵍ p.x.le (hi.add (A.add L)) ⊓ᵍ hi.le p.v ⊓ᵍ
    p.y.le ((h.w n).add (p.v.mul (p.r.sub o))) ⊓ᵍ (h.w n).le (h.unit n)).imply
    (fun k => (p.atRow k).LeftCheck (p.v.read k) (i.read k) ((h.w n).read k)
      (lo.read k) (hi.read k) ((h.extra n).read k) (cell h.t k) (cell h.z k)
      (A.read k) (L.read k) (D.read k)) (by
      intro k _ e
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := e
      change p.y.read k ≤ (h.w n).read k + p.v.read k*(p.r.read k-1) at h6
      rw [mul_comm] at h6
      exact ⟨h1,h2,h3,h4,h5,h6,h7⟩)

theorem left_ok {r : ℕ} {h : Toll} {al dz : ℕ} (hr : r ≤ 2^6)
    (ok : ((p.expand r).sideTest (Vec.coords n r 6) h al dz).test = true)
    {i} (hi : i<n) (he : (p.atRow i).r = r)
    (f : (p.atRow i).Fit (p.u.read i) (p.v.read i)) :
    (p.atRow i).foot 0 ≤ (p.atRow i).w ∧
      Cover (batch (p.atRow i).r (p.atRow i).leftHole)
        (∑ j ∈ range r, h.f (Toll.single (n*r)) (i+j*n)) := by
  have each (j) (hj : j<r) :
      (p.atRow i).foot j ≤ (p.atRow i).w ∧
        Cover {(p.atRow i).leftHole j} (h.f (Toll.single (n*r)) (i+j*n)) := by
    have u := ((p.expand r).sideTest (Vec.coords n r 6) h al dz).sound ok _ (idx hi hj)
    dsimp only [sideTest,Guard.imply] at u
    rw [p.expand_at hi,Vec.coords_read hi hj _ hr] at u
    simp only [expand,Vec.repeat_read _ hi] at u
    exact u.cover f (by omega)
  rw [he]
  exact ⟨(each 0 (he ▸ f.rows)).1,Cover.batch _ (fun j hj => (each j hj).2)⟩

theorem short_ok {k : ℕ} {h : Toll} (hk : k ≤ 2^10)
    (ok : ((p.expand k).shortTop (Vec.coords n k 10) h).test = true)
    {i} (hi : i<n) (he : (p.atRow i).c = k)
    (f : (p.atRow i).Fit (p.u.read i) (p.v.read i)) :
    Cover (batch (p.atRow i).c (p.atRow i).topHole)
      (∑ j ∈ range k, h.f (Toll.single (n*k)) (i+j*n)) := by
  rw [he]
  apply Cover.batch
  intro j hj
  have u := ((p.expand k).shortTop (Vec.coords n k 10) h).sound ok _ (idx hi hj)
  dsimp only [shortTop,Guard.imply] at u
  rw [p.expand_at hi,Vec.coords_read hi hj _ hk] at u
  simp only [expand,Vec.repeat_read _ hi] at u
  exact u.cover f (by omega)

theorem wide_ok {h : Toll} (ok : (p.largeTop h).test = true)
    {i} (hi : i<n) (f : (p.atRow i).Fit (p.u.read i) (p.v.read i)) :
    Cover (batch (p.atRow i).c (p.atRow i).topHole) (h.f (p.c.widen 20) i) := by
  have v := (p.largeTop h).sound ok _ hi
  dsimp only [largeTop,Guard.imply] at v
  exact v.cover f
end P30.Fields

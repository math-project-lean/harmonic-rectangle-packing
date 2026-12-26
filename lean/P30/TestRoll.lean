import P30.Roll
import P30.Price

/-! Integer upper and lower bounds on the two endpoint heights.
All intermediate quantities in this section are checked in parallel. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def ceilingLoad := 4176*Q/100
def openCharge (x y u : ℕ) := (cumU x+cumK y)*scale + cumC x*(u+1)
def closeCharge (x y v : ℕ) := cumK x*scale + cumC y*v

theorem window_ok {x y j u v : ℕ} (hj : 0<j) (hu : mass ≤ (u+1)*j^3)
    (hv : v*(j+16)^3 ≤ mass)
    (hr : (openCharge x y u - closeCharge x y v)*(j+15) ≤ ceilingLoad) :
    norm j (lead j x + lag j y) ≤ 0.87 := by
  have hu' : heightAt j ≤ (u:ℝ)+1 := by
    rw [heightAt_formula,div_le_iff₀ (by positivity)]
    exact_mod_cast hu
  have he : lead j x + lag j y ≤ (openCharge x y u:ℝ) - (closeCharge x y v:ℝ) := by
    have ha := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) (cumC x))
    have hb := mul_le_mul_of_nonneg_left (heightAt_upper (by omega) hv)
      (Nat.cast_nonneg (α:=ℝ) (cumC y))
    simp only [lead,lag,openCharge,closeCharge,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only [ha,hb]
  have le : (openCharge x y u:ℝ) - (closeCharge x y v:ℝ) ≤
      ((openCharge x y u - closeCharge x y v:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show openCharge x y u ≤ openCharge x y u - closeCharge x y v + closeCharge x y v by omega)
  have e := mul_le_mul_of_nonneg_left (he.trans le) (by positivity : 0≤(j:ℝ)+15)
  rw [norm,div_le_iff₀ (by have := Q_real_pos;positivity)]
  refine e.trans (le_trans ?_ (show (ceilingLoad:ℝ) ≤ 0.87*(48*(Q:ℝ)) from by
    norm_num [ceilingLoad,Q]))
  rw [mul_comm]
  exact_mod_cast hr

variable {n : ℕ}
def Vec.indices (n a : ℕ) :=
  (Vec.col n (repeatN n a) 0 19).add (((Vec.num n 1).scan 18).step 1)

theorem Vec.indices_read {a i} (ha : a < 2^19) (hi : i<n) (hn : n≤2^18) :
    (Vec.indices n a).read i = a+i := by
  change readAt (cell (repeatN n a) i) 0 19 +
    (if i<1 then 0 else ((Vec.num n 1).scan 18).read (i-1)) = _
  rw [rep_repeat n (ha.trans (by decide : 2^19<R)) _ hi,readAt,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt ha]
  congr 1
  split
  · omega
  next h =>
    rw [Vec.scan_read _ _ _ (by omega)]
    change (∑ _ ∈ range (i-1+1), (1:ℕ)) = _
    simp [Nat.sub_add_cancel (le_of_not_gt h)]

def checkRisk (j : Vec n 19) (w z levels : ℕ) :=
  let u := Vec.col n levels 0 48
  let v := Vec.col n levels 48 48
  let o := Vec.num n 1
  let g := u.add o
  let massV := Vec.num n mass
  let t := j.add (Vec.num n 16)
  let a := Vec.col n w 0 34
  let b := Vec.col n w 34 49
  let c := Vec.col n w 83 45
  let d := Vec.col n z 34 49
  let e := Vec.col n z 83 45
  let l := ((a.add d).factor scale).add (g.mul c)
  let r := (b.factor scale).add (v.mul e)
  (o.le j ⊓ᵍ massV.le (g.mul j.cubed) ⊓ᵍ (v.mul ((t.mul t).mul t)).le massV ⊓ᵍ
    ((l.sub r).mul (j.add (Vec.num n 15))).le (Vec.num n ceilingLoad)).imply
    (fun i => norm (j.read i) (lead (j.read i) (cell w i) + lag (j.read i) (cell z i)) ≤ 0.87)
    (by
      intro i _ h
      obtain ⟨h1,h2,h3,h4⟩ := h
      change mass ≤ (u.read i+1)*j.cubed.read i at h2
      rw [Vec.cubed_read] at h2
      change v.read i*(t.read i*t.read i*t.read i) ≤ mass at h3
      rw [←pow_two,←pow_succ] at h3
      change ((a.read i+d.read i)*scale + (u.read i+1)*c.read i -
          (b.read i*scale + v.read i*e.read i))*(j.read i+15) ≤ ceilingLoad at h4
      rw [mul_comm _ (c.read i),mul_comm _ (e.read i)] at h4
      exact window_ok h1 h2 h3 h4)

namespace Deck
variable (d : Deck)
def move : Guard d.n :=
  let j := Vec.col d.n d.p 0 19
  let x := d.state
  let y := down x 1
  let o := Vec.num d.n 1
  (j.eq (Vec.col d.n d.q 0 19) ⊓ᵍ
   (Vec.col d.n d.p 127 1).eq o ⊓ᵍ (Vec.col d.n d.q 127 1).eq o ⊓ᵍ
   ((Vec.col d.n x 0 34).add (Vec.col d.n d.p 19 28)).eq
     ((Vec.col d.n y 0 34).add (Vec.col d.n d.q 19 28)) ⊓ᵍ
   ((Vec.col d.n x 34 49).add (Vec.col d.n d.p 47 41)).eq
     ((Vec.col d.n y 34 49).add (Vec.col d.n d.q 47 41)) ⊓ᵍ
   ((Vec.col d.n x 83 45).add (Vec.col d.n d.p 88 39)).eq
     ((Vec.col d.n y 83 45).add (Vec.col d.n d.q 88 39))).imply
    (fun i => Movement (slot (cell d.p i)) (cell d.p i) (cell d.q i)
      (cell d.state i) (cell d.state (i+1))) (by
      intro i _ h
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
      rw [←cell_down]
      exact ⟨rfl,Eq.symm h1,h2,h3,h4,h5,h6⟩)

def guard (levels : ℕ) : Guard d.n :=
  let j := Vec.col d.n d.p 0 19
  j.eq (Vec.indices d.n d.base) ⊓ᵍ d.move ⊓ᵍ checkRisk j d.state (down d.state 16) levels

def test (levels : ℕ) : Bool :=
  Nat.blt d.base (2^19) && Nat.ble d.n (2^18) && (d.guard levels).test

theorem valid_of_test {levels} (ok : d.test levels = true) : d.valid := by
  simp only [test,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  intro i hi
  obtain ⟨h1,h2,h3⟩ := (d.guard levels).sound ok.2 _ hi
  have hj : slot (cell d.p i) = d.base+i := Eq.trans h1 (Vec.indices_read ok.1.1 hi ok.1.2)
  rw [←hj,←cell_down (d:=16)]
  exact ⟨h2,h3⟩

#print axioms valid_of_test
end Deck
end P30

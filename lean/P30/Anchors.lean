import P30.Table
import HR.Start

/-! Concrete initial and final ports and two label endpoints. -/
noncomputable section
namespace P30
open HR HR.Fixed Finset

def low (x : ℕ) := x &&& (R-1)
theorem low_eq (x) : low x = cell x 0 := by
  rw [low,cell,pow_zero,Nat.div_one,R,Nat.and_two_pow_sub_one_eq_mod]

def unpack : ℕ → ℕ → ℕ → List Rect
  | 0,_,_ => []
  | n+1,h,w => port (low h) (low w) :: unpack n (down h 1) (down w 1)

theorem unpack_listed (n h w : ℕ) :
    pins ⟨n,h,w⟩ = listed (unpack n h w : Ports) := by
  induction n generalizing h w with
  | zero => simp [pins_def,unpack]
  | succ n ih =>
    rw [unpack]
    change _ = listed (port (low h) (low w) ::ₘ (unpack n (down h 1) (down w 1) : Ports))
    rw [←Multiset.singleton_add,listed_add,listed_one,
      ←ih,pins_def,pins_def,sum_range_succ',low_eq,low_eq,add_comm]
    simp only [cell_down]

def original := HR.Start.P :: HR.Start.waiting
def inlet (b : Slab) := unpack b.len b.fst b.snd = original

def exitHeight := 8934201666853969494 + (8934201666853970657-8934201666853969494)*Q
def exitWidth := 8767051039057630762 + (8767051039057630791-8767051039057630762)*Q
def outlet : Slab := ⟨1,exitHeight,exitWidth⟩

def firstMark := Slab.one 1 2000
def stopMark := Slab.one 1 M

end P30

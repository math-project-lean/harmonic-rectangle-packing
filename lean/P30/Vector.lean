import P30.Switch
import P30.Shelf

/-! Small verified arithmetic circuits. `size` bounds the bits occupied by
one cell. A field is a total function, even for malformed proof data.
Comparisons are simultaneous, including saturated subtraction. -/
namespace P30
variable {n m b c s x y : ℕ} {f g : ℕ → ℕ}

def trim (n x : ℕ) := x &&& (up 1 n - 1)
theorem trim_eq (n x : ℕ) : trim n x = x % R^n := by
  rw [trim,up,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  rfl
theorem trim_lt (n x : ℕ) : trim n x < up 1 n := by
  rw [trim_eq,up_eq,one_mul]; exact Nat.mod_lt _ (pow_pos Rpos n)
theorem trim_rep (n x : ℕ) : Rep n (trim n x) (cell x) := by
  intro i hi
  rw [trim_eq,cell,cell]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  rw [hk,show R^(i+1+k) = R^i*(R*R^k) by rw [pow_add,pow_succ,mul_assoc]]
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right R (R^k))]

theorem Rep.shift (h : Rep n x f) {k : ℕ} (hs : k+b ≤ bits) :
    Rep n (fields n x k b) (fun i => f i / 2^k % 2^b) := by
  intro i hi
  dsimp only
  rw [fields,cap,cell_and,rep_repeat n (show 2^b-1 < R by
    have hlt : 2^b ≤ R := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : b≤bits)
    have := Nat.two_pow_pos b;omega) _ hi,Nat.and_two_pow_sub_one_eq_mod,←h i hi,
    cell_pow,cell_pow,←Nat.shiftRight_add,Nat.add_comm k,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ k]
  have hd : 2^b ∣ 2^bits := Nat.pow_dvd_pow _ (by omega : b ≤ bits)
  have hd' : 2^k*2^b ∣ 2^bits := by rw [←pow_add]; exact Nat.pow_dvd_pow _ hs
  rw [Nat.mod_mod_of_dvd _ hd, ←Nat.mod_mul_right_div_self,
      ←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd']

private theorem cutoff {a d : ℕ} (ha : a<high) (hd : d<high) :
    let v := high + a - d
    v &&& (v / 2^127 % 2 * (2^127-1)) = a - d := by
  intro v
  change v &&& (v / high % 2 * (high-1)) = _
  have hp : 0 < high := by decide
  by_cases h : d≤a
  · have e : v = a-d+high := by dsimp [v];omega
    have hl : a-d<high := (Nat.sub_le _ _).trans_lt ha
    have hv : v / high = 1 := by
      rw [e,Nat.add_div_right _ hp,Nat.div_eq_of_lt hl]
    rw [hv,show 1%2=1 by decide,one_mul]
    change v &&& (2^127-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,e,←show high = 2^127 from rfl,Nat.add_mod_right,Nat.mod_eq_of_lt hl]
  · have hv : v < high := by unfold v;omega
    rw [Nat.div_eq_of_lt hv]
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

def sat (n x y : ℕ) :=
  let t := repeatN n high + x + up 1 n - trim n y
  let a := (t >>> 127) &&& ones n
  t &&& spread 127 a

theorem Rep.sat (p : Rep n x f) (q : Rep n y g)
    (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    Rep n (P30.sat n x y) (fun i => f i-g i) := by
  let t := repeatN n high + x + up 1 n - trim n y
  have hT := rep_repeat n (by decide : high<R)
  have hu : Rep n (up 1 n) (fun _ => 0) := fun _ hi => cell_up_zero _ hi
  have ht : Rep n t (fun i => high+f i-g i) := by
    have h0 (i) (hi : i<n) : high+f i < R := by
      have := hf i hi
      rw [show R=high+high by decide];omega
    have he : trim n y ≤ repeatN n high+x+up 1 n :=
      (trim_lt n y).le.trans (Nat.le_add_left _ _)
    have hs := ((hT.add p h0).add hu (fun i hi => by simpa using h0 i hi)).sub
      ((trim_rep n y).ext q) he (fun i hi => by have := hg i hi;omega)
    simpa only [Nat.add_zero] using hs
  have lo := ht.lowbit 127 (by decide)
  have mask := lo.spread 127 (by decide) (fun i _ => by
    exact Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0<2)))
  exact (ht.band mask).ext fun i hi => cutoff (hf i hi) (hg i hi)

structure Vec (n size : ℕ) where
  word : ℕ
  read : ℕ → ℕ
  rep : Rep n word read
  bound : ∀ i < n, read i < 2^size

structure Guard (n : ℕ) where
  test : Bool
  pred : ℕ → Prop
  sound : test = true → ∀ i < n, pred i

def Guard.both (a b : Guard n) : Guard n where
  test := a.test && b.test
  pred i := a.pred i ∧ b.pred i
  sound := by
    intro h i hi
    simp only [Bool.and_eq_true] at h
    exact ⟨a.sound h.1 i hi,b.sound h.2 i hi⟩

namespace Vec

def take (n x pos size : ℕ) (h : size < bits := by decide) : Vec n size :=
  ⟨fields n x pos size,fld x pos size,fld_rep _ _ _ h,fun i _ => fld_lt _ _ _ i⟩

def num (n c : ℕ) (h : c < R := by decide) : Vec n (c.log2+1) :=
  ⟨repeatN n c,fun _ => c,rep_repeat n h,fun _ _ => Nat.lt_log2_self⟩

def zero (n : ℕ) : Vec n 0 := ⟨0,fun _ => 0,Rep.zero n,by intros;decide⟩

theorem small (u : Vec n b) (h : b ≤ 127) (i : ℕ) (hi : i<n) : u.read i < high :=
  (u.bound i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)

theorem under (u : Vec n b) (h : b ≤ 128) (i : ℕ) (hi : i<n) : u.read i < R :=
  (u.bound i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)

def add (a : Vec n b) (d : Vec n c) (h : max b c < 128 := by decide) :
    Vec n (max b c+1) :=
  let p := fun i => a.read i + d.read i
  have e (i : ℕ) (hi : i<n) : p i < 2^(max b c+1) := by
    have h1 := (a.bound i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_left b c))
    have h2 := (d.bound i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right b c))
    rw [pow_succ];unfold p;omega
  ⟨a.word+d.word,p,a.rep.add d.rep (fun i hi =>
    (e i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)),e⟩

def sub (a : Vec n b) (d : Vec n c) (h : b ≤ 127 := by decide) (k : c ≤ 127 := by decide) :
    Vec n b :=
  ⟨sat n a.word d.word,fun i => a.read i-d.read i,a.rep.sat d.rep (a.small h) (d.small k),
    fun i hi => (Nat.sub_le _ _).trans_lt (a.bound i hi)⟩

def mul (a : Vec n b) (d : Vec n c) (h : b+c ≤ 127 := by decide) : Vec n (b+c) :=
  let p := fun i => a.read i * d.read i
  have e (i : ℕ) (hi : i<n) : p i < 2^(b+c) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (a.bound i hi) (d.bound i hi)
  ⟨times n c a.word d.word,p,a.rep.times d.rep (a.small (by omega)) d.bound
      (fun i hi => (e i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)) (by omega),e⟩

def factor (a : Vec n b) (d : ℕ) (h : b+d.log2+1 ≤ 128 := by decide) :
    Vec n (b+d.log2+1) :=
  let p := fun i => a.read i*d
  have e (i : ℕ) (hi : i<n) : p i < 2^(b+d.log2+1) := by
    rw [add_assoc,pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (a.bound i hi) Nat.lt_log2_self
  ⟨a.word*d,p,a.rep.scale d (fun i hi =>
    (e i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h)),e⟩

def slice (u : Vec n s) (pos size : ℕ) (h : pos+size ≤ bits := by decide) : Vec n size :=
  ⟨fields n u.word pos size,fun i => u.read i/2^pos%2^size,
    u.rep.shift h, fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def le (a : Vec n b) (d : Vec n c) (h : b ≤ 127 := by decide) (k : c ≤ 127 := by decide) :
    Guard n := ⟨checkLE n a.word d.word,fun i => a.read i ≤ d.read i,
    a.rep.check d.rep (a.small h) (d.small k)⟩

def eq (a : Vec n b) (d : Vec n c) : Guard n :=
  ⟨Nat.beq a.word d.word,fun i => a.read i = d.read i,by
    intro e i hi; rw [←a.rep i hi,←d.rep i hi,Nat.beq_eq.mp e]⟩

def equalWord (a : Vec n b) (x : ℕ) : Guard n :=
  ⟨Nat.beq a.word x,fun i => cell x i = a.read i,by
    intro e i hi;rw [← Nat.beq_eq.mp e];exact a.rep i hi⟩

end Vec
end P30

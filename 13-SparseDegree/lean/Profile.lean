import Std

namespace Sparse
theorem partitionR (deg w r : Nat) (hw : deg ≤ w+4)
    (hm : 2*r+w<deg) : r≤1 := by omega

theorem partitionA (deg a : Nat) (hm : 2*a ≤ deg+max 4 (deg-4)) :
    a≤5+(deg-7) := by omega

theorem pathBound : 981^20*567^3 < 1000^20*500^3 := by decide +kernel

def stationary (d : Nat) : Bool :=
  let p := 981^2 * 567^(2*(d-4))
  let q := 1000^2 * 500^(2*(d-4))
  decide ((d^2*q-p)^(d+1) < p*q^d*d^d*(d+1)^(d+1))
theorem stationaryBounds : [4,5,6,7,8].all stationary = true := by decide +kernel

theorem tail : (8*981^2*567^10 > 27*1000^2*500^10) ∧
    (9*567^2>10*500^2) := by decide +kernel
#print axioms partitionR
#print axioms partitionA
#print axioms pathBound
#print axioms stationaryBounds
#print axioms tail
end Sparse

namespace Profile
abbrev Q := Nat × Nat
def mul (a b : Q) : Q := (a.1*b.1,a.2*b.2)
def pow (a : Q) (k : Nat) : Q := (a.1^k,a.2^k)
def weight (i j scale : Nat) : Q :=
  let n := 12*scale
  ((n-i)^(n-i)*(n-j)^(n-j), n^n*(n-i-j)^(n-i-j))

def entropy (i t h w : Nat) : Q :=
  ((12*t)^(2*i)*(12*h)^(12-2*i),i^(2*i)*(12-2*i)^(12-2*i)*w^12)

def sufficient (t s b i j : Nat) : Bool :=
  let r := 37-2*t-b*s
  let u := 38-2*s-t
  let a := mul (entropy i t 2 t) (pow (entropy j s 1 (s-1)) b)
  let c := mul (pow (weight i i 1) (r/t)) (pow (weight j j 1) (u/s*b))
  let e := mul (pow (weight i i t) (r%t)) (pow (weight j j s) ((u%s)*b))
  let v := mul (mul a c) (mul e (pow (weight i j 1) (2*b)))
  decide (5*v.1>7*v.2)

def check (t s b : Nat) : Bool :=
  if 3*t+b*s≤37 ∧ 2*s+t≤38 then
    sufficient t s b 2 3 || sufficient t s b 3 4 ||
    sufficient t s b 3 2 || sufficient t s b 3 3
  else true

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem certificate :
    ((List.range 12).all fun t => (List.range 18).all fun s =>
        (List.range 18).all fun b => check (t+1) (s+2) (b+1)) = true := by
  decide +kernel
#print axioms certificate
end Profile

namespace Profile
/-- No unenumerated parameter choices under the two degree budgets. -/
theorem universal (t s b D U E V : Nat) (t0 : 1 ≤ t) (s0 : 2 ≤ s)
    (b0 : 1 ≤ b) (d0 : 1 ≤ D)
    (a : 2*t + D*t + b*s + E ≤ 37) (c : 2*s + t + U*s + V ≤ 38) :
    sufficient t s b 2 3 = true ∨ sufficient t s b 3 4 = true ∨
    sufficient t s b 3 2 = true ∨ sufficient t s b 3 3 = true := by
  have h1 := Nat.mul_le_mul_right t d0
  have h2 := Nat.mul_le_mul_left b s0
  have e : 3*t + b*s ≤ 37 ∧ 2*s + t ≤ 38 := by omega
  have cert := certificate
  simp only [List.all_eq_true,List.mem_range] at cert
  have p := cert (t-1) (by omega) (s-2) (by omega) (b-1) (by omega)
  rw [Nat.sub_add_cancel t0,Nat.sub_add_cancel s0,Nat.sub_add_cancel b0,check,if_pos e] at p
  simp only [Bool.or_eq_true] at p
  grind

/-- Products along j noninitial vertices with total excess h.
The twentieth power clears the fractional exponent 3/20. -/
theorem productBound (j h C : Nat) (path : 20*h ≤ 20*C+3*j) :
    981^(20*j) * 567^(20*h) * (1000^20 * 500^3)^j * 500^(20*C) ≤
    1000^(20*j) * 500^(20*h) * (981^20 * 567^3)^j * 567^(20*C) := by
  have q : 567^(20*h) * 500^(20*C+3*j) ≤ 500^(20*h) * 567^(20*C+3*j) := by
    generalize ea : 20*h = a at *
    generalize eb : 20*C+3*j = b at *
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le path
    rw [Nat.pow_add,Nat.pow_add]
    have m := Nat.mul_le_mul_left (567^a * 500^a) (Nat.pow_le_pow_left (by decide : 500 ≤ 567) k)
    rw [← Nat.mul_assoc,← Nat.mul_assoc (500^a), Nat.mul_comm (500^a) (567^a)]
    exact m
  rw [Nat.pow_add,Nat.pow_add] at q
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  have u := Nat.mul_le_mul_left (981^(20*j)*1000^(20*j)) q
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 981^(20*j)*1000^(20*j)*(567^(20*h)*(500^(20*C)*500^(3*j)))))
    (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))
end Profile
#print axioms Profile.universal
#print axioms Profile.productBound

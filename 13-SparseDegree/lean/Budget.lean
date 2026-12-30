import Profile
namespace Profile

def Le (x y : Q) := x.1*y.2 ≤ y.1*x.2
theorem leMul {x y u v : Q} (h : Le x y) (k : Le u v) : Le (mul x u) (mul y v) := by
  unfold Le mul at *
  dsimp only
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : x.1*u.1*(y.2*v.2)=x.1*y.2*(u.1*v.2)))
    (Nat.le_trans (Nat.mul_le_mul h k) (Nat.le_of_eq (by ac_rfl)))

theorem lePow {x y : Q} (h : Le x y) (n : Nat) : Le (pow x n) (pow y n) := by
  unfold Le pow
  dsimp only
  rw [←Nat.mul_pow,←Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

theorem leSelf (x : Q) : Le x x := Nat.le_refl _
theorem powAdd (x : Q) (a b : Nat) : pow x (a+b) = mul (pow x a) (pow x b) := by
  simp [pow,mul,Nat.pow_add]
theorem powMul (x : Q) (a b : Nat) : pow x (a*b) = pow (pow x a) b := by
  simp [pow,Nat.pow_mul]

theorem reduce (x y : Q) (t a b c d : Nat) (ht : 0<t)
    (h : Le x (pow y t)) (low : y.1 ≤ y.2) (yp : 0<y.2)
    (ha : a*t+b≤c) :
    Le (mul (pow x (c/t*d)) (pow y (c%t*d))) (mul (pow x (a*d)) (pow y (b*d))) := by
  have e := Nat.mod_add_div c t
  have k := (Nat.le_div_iff_mul_le ht).mpr (show a*t≤c by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le k
  rw [hm,Nat.mul_add] at e
  have l : b ≤ t*m+c%t := by rw [Nat.mul_comm a t] at ha;omega
  have w : Le (mul (pow x m) (pow y (c%t))) (pow y b) := by
    have z := leMul (lePow h m) (leSelf (pow y (c%t)))
    rw [←powMul,←powAdd] at z
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l
    rw [hr] at z
    unfold Le mul pow at *
    dsimp only at z ⊢
    rw [Nat.pow_add,Nat.pow_add] at z
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos yp (n:=r))
    rw [Nat.mul_assoc]
    apply Nat.le_trans z
    rw [Nat.mul_right_comm (y.1^b) _ (y.2^r)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))
  have z := leMul (leSelf (pow x a)) w
  have e' : mul (pow x a) (mul (pow x m) (pow y (c%t))) =
      mul (pow x (c/t)) (pow y (c%t)) := by
    rw [hm,powAdd];simp [mul,Nat.mul_assoc]
  rw [e'] at z
  simpa only [pow,mul,Nat.pow_mul,Nat.mul_pow] using lePow z d


def good (i t : Nat) :=
  let x := weight i i 1
  let y := weight i i t
  decide (x.1*(pow y t).2 ≤ (pow y t).1*x.2 ∧ y.1≤y.2 ∧ 0<y.2)

set_option maxRecDepth 10000
theorem unitCosts : ((List.range 19).all fun u => (List.range 3).all fun j =>
    good (j+2) (u+1)) = true := by decide +kernel

def factor (i t a b d : Nat) := mul (pow (weight i i 1) (a*d)) (pow (weight i i t) (b*d))
theorem cost (i t a b c d : Nat) (hi : 2≤i ∧ i≤4) (ht : 0<t ∧ t≤19)
    (budget : a*t+b ≤ c) :
    Le (factor i t (c/t) (c%t) d) (factor i t a b d) := by
  have ok := unitCosts
  simp only [List.all_eq_true,List.mem_range] at ok
  have z := ok (t-1) (by omega) (i-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2≤i),Nat.sub_add_cancel ht.1] at z
  simp only [good,decide_eq_true_eq] at z
  exact reduce _ _ _ _ _ _ _ ht.1 z.1 z.2.1 z.2.2 budget

def value (t s b i j D U E V : Nat) :=
  let start := mul (entropy i t 2 t) (pow (entropy j s 1 (s-1)) b)
  mul (mul start (mul (factor i t D E 1) (factor j s U V b))) (pow (weight i j 1) (2*b))

theorem selfPower (n : Nat) : 0<n^n := by
  cases n with
  | zero => decide
  | succ n => exact Nat.pow_pos (by omega)

theorem denom (i j n : Nat) : 0<(weight i j n).2 := Nat.mul_pos (selfPower _) (selfPower _)
theorem denE (i t h w : Nat) (hi : 0<i) (hw : 0<w) : 0<(entropy i t h w).2 :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hi) (selfPower _)) (Nat.pow_pos hw)

theorem denF (i t a b d : Nat) : 0<(factor i t a b d).2 :=
  Nat.mul_pos (Nat.pow_pos (denom _ _ _)) (Nat.pow_pos (denom _ _ _))

theorem checked (t s b i j D U E V : Nat)
    (t0 : 1≤t ∧ t≤19) (s0 : 2≤s ∧ s≤19)
    (hi : 2≤i ∧ i≤4) (hj : 2≤j ∧ j≤4)
    (a : 2*t+D*t+b*s+E≤37) (c : 2*s+t+U*s+V≤38)
    (test : sufficient t s b i j=true) :
    5*(value t s b i j D U E V).1 > 7*(value t s b i j D U E V).2 := by
  let r := 37-2*t-b*s
  let w := 38-2*s-t
  let start := mul (entropy i t 2 t) (pow (entropy j s 1 (s-1)) b)
  let m := pow (weight i j 1) (2*b)
  let z := value t s b i j (r/t) (w/s) (r%t) (w%s)
  let v := value t s b i j D U E V
  have h : Le z v := leMul (leMul (leSelf start) (leMul
      (cost i t D E r 1 hi t0 (by unfold r;omega))
      (cost j s U V w b hj (by omega) (by unfold w;omega)))) (leSelf m)
  have gt : 5*z.1 > 7*z.2 := by
    simp only [sufficient,decide_eq_true_eq,mul] at test
    simp only [z,value,factor,mul,Nat.mul_one,r,w]
    have tr {a b c d : Nat} (h : b<c) (e : a=b) (f : c=d) : a<d := by omega
    exact tr test (by ac_rfl) (by ac_rfl)
  have vp : 0<v.2 := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (denE i t 2 t (by omega) t0.1) (Nat.pow_pos (denE j s 1 (s-1) (by omega) (by omega))))
    (Nat.mul_pos (denF _ _ _ _ _) (denF _ _ _ _ _))) (Nat.pow_pos (denom _ _ _))
  unfold Le at h
  change 7*v.2 < 5*v.1
  apply Nat.lt_of_mul_lt_mul_right (a:=z.2)
  calc
    _ = (7*z.2)*v.2 := by ac_rfl
    _ < (5*z.1)*v.2 := Nat.mul_lt_mul_of_pos_right gt vp
    _ = 5*(z.1*v.2) := by ac_rfl
    _ ≤ 5*(v.1*z.2) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem allBudgets (t s b D U E V : Nat) (t0 : 1 ≤ t) (s0 : 2 ≤ s)
    (b0 : 1 ≤ b) (d0 : 1 ≤ D)
    (a : 2*t + D*t + b*s + E ≤ 37) (c : 2*s + t + U*s + V ≤ 38) :
    ∃ i j, (i,j) ∈ [(2,3),(3,4),(3,2),(3,3)] ∧
      5*(value t s b i j D U E V).1 > 7*(value t s b i j D U E V).2 := by
  have := Nat.mul_le_mul_right t d0
  have go := fun i j => checked t s b i j D U E V (by omega) (by omega)
  rcases universal t s b D U E V t0 s0 b0 d0 a c with h|h|h|h
  · exact ⟨2,3,by decide,go _ _ (by decide) (by decide) a c h⟩
  · exact ⟨3,4,by decide,go _ _ (by decide) (by decide) a c h⟩
  · exact ⟨3,2,by decide,go _ _ (by decide) (by decide) a c h⟩
  · exact ⟨3,3,by decide,go _ _ (by decide) (by decide) a c h⟩
end Profile
#print axioms Profile.allBudgets

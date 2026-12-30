import Compute
namespace Line.Gap

/- A rational interval name of a real number. Endpoints are natural fractions.
Each lower endpoint is at most every upper endpoint. Widths go to zero with
an explicit modulus. Intersection therefore specifies a unique nonnegative
real. This representation uses neither floating point nor a real-number axiom. -/
structure Fraction where
  num : Nat
  denom : Nat

def LE (a b : Fraction) := a.num*b.denom ≤ b.num*a.denom

def Below (a b : Fraction) (err scale : Nat) :=
  a.num*b.denom*scale ≤ b.num*a.denom*scale + err*a.denom*b.denom

structure Name (lo hi : Nat → Fraction) (constant : Nat) : Prop where
  positive : ∀ n, 0<(lo n).denom ∧ 0<(hi n).denom
  cross : ∀ n m, LE (lo n) (hi m)
  narrow : ∀ n, Below (hi n) (lo n) constant (n+1)

-- All functions defining the endpoints are executable, albeit exponential
-- or worse. A zero lower endpoint truncates a negative raw lower bound.
def L (q h r : Nat) : Fraction := ⟨low q r (tiles q r h), base q r h⟩
def U (q h r : Nat) : Fraction := ⟨tiles q r h,den q r⟩
def alphaLow (q h : Nat) : Fraction := ⟨(q-1)^2,h*q^2⟩
def alphaHigh (q : Nat) : Fraction := ⟨(q-1)^2,q^2⟩
def norm (q k E : Nat) : Fraction := ⟨E,q^k⟩

def Optimal (q k h B E : Nat) :=
  Covers q k (k+h-1) B E ∧ ∀ m, Covers q k (k+h-1) B m → E ≤ m

variable {q h B k r : Nat}

theorem optimum (hq : 2 ≤ q) (hh : 1 ≤ h) (hk : 2 ≤ k) (hb : k ≤ B) :
    ∃ E, Optimal q k h B E := by
  suffices ∀ n, Covers q k (k+h-1) B n → ∃ E, Optimal q k h B E by
    exact this _ (oneMore hq hk hh hb)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c
    by_cases g : ∃ m, m<n ∧ Covers q k (k+h-1) B m
    · obtain ⟨m,l,e⟩ := g;exact ih _ l e
    · exact ⟨n,c,fun m e => Nat.le_of_not_gt (fun l => g ⟨m,l,e⟩)⟩

theorem name9 (hq : 2 ≤ q) (hh : 1 ≤ h) : Name (L q h) (U q h) (h+2) := by
  constructor
  · intro n
    exact ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by omega)),
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩
  · exact fun n m => compatible hq hh (computed n hq hh) (computed m hq hh)
  · intro n
    unfold Below U L
    simp only
    rw [Nat.mul_right_comm (h+2)]
    exact width hq hh (computed n hq hh)

theorem accuracy (hq : 2 ≤ q) (hh : 1 ≤ h) (n : Nat) :
    Below (U q h ((h+2)*2^n)) (L q h ((h+2)*2^n)) 1 (2^n) := by
  have e := (name9 hq hh).narrow ((h+2)*2^n)
  unfold Below at *
  apply Nat.le_of_mul_le_mul_left _ (show 0<h+2 by omega)
  by_cases l : (U q h ((h+2)*2^n)).num * (L q h ((h+2)*2^n)).denom ≤
      (L q h ((h+2)*2^n)).num * (U q h ((h+2)*2^n)).denom
  · apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_right _ _)
  · grind

theorem chooseScale (k : Nat) (hk : 4 ≤ k) :
    ∃ r, 4*(r+1)^2 ≤ k ∧ k < 4*(r+2)^2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : 4 ≤ k
    · obtain ⟨r,u,v⟩ := ih l
      by_cases e : k+1<4*(r+2)^2
      · exact ⟨r,by omega,e⟩
      · refine ⟨r+1,?_,?_⟩
        · exact Nat.le_of_not_gt e
        · have t : 4*(r+2)^2 < 4*(r+1+2)^2 := by
            simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_two]
            omega
          exact Nat.lt_of_le_of_lt v t
    · exact ⟨0,by omega,by omega⟩

theorem approx {E : Nat} (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hk : 4*threshold q h ≤ k) (hr : 4*(r+1)^2 ≤ k)
    (hb : k ≤ B) (opt : Optimal q k h B E) :
    Below (L q h r) (norm q k E) 1 (r+1) ∧
    Below (norm q k E) (U q h r) 15 (r+1) := by
  let t := (k-r)/2
  let s := k-r-t
  have z : r+1 ≤ (r+1)^2 := by
    simpa using Nat.pow_le_pow_right (show 0<r+1 by omega) (show 1 ≤ 2 by decide)
  have tr : (r+1)^2 ≤ t := by unfold t; omega
  have eq : r+t+s=k := by unfold s t;omega
  have ht : threshold q h ≤ t := by unfold t;omega
  have b := computed r hq hh
  constructor
  · have a := lowBound q r h B E k _ hq hh (by omega) b opt.1
    have y := Nat.mul_le_mul_right (r+1) a
    have c := Nat.mul_le_mul_left (base q r h)
      (show r+1 ≤ q^k from Nat.le_trans (by omega) (growth hq k))
    change low q r (tiles q r h)*q^k*(r+1) ≤ E*base q r h*(r+1)+1*base q r h*q^k
    grind
  · obtain ⟨m,c,a⟩ := highBound q r h t s B _ hq hh ht (by omega)
      (by unfold s t;omega) (by unfold s t;omega) (by omega) b
    rw [eq] at c a
    have u := Nat.le_trans (Nat.mul_le_mul_left _ (opt.2 _ c)) a
    have y := Nat.mul_le_mul_left (15*(r+1)*q^r*q^k) tr
    change E*den q r*(r+1) ≤ tiles q r h*q^k*(r+1) + 15*q^k*den q r
    apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    have d := Nat.mul_le_mul_left (r+1) u
    unfold den slack at *
    grind

/-- Theorem 9 in rational interval form. For an accuracy of 2^(-n) use
the two endpoints in accuracy. The integer r chosen below has
sqrt(k)/4 < r+1 <= sqrt(k)/2. All estimates are uniform over B >= k. -/
theorem theorem9 (q h : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    Name (L q h) (U q h) (h+2) ∧
    (∀ r, Minimum q r h (tiles q r h) ∧ LE (alphaLow q h) (U q h r) ∧
      LE (L q h r) (alphaHigh q)) ∧
    ∀ k, 4*threshold q h ≤ k →
      ∃ r, 4*(r+1)^2 ≤ k ∧ k < 16*(r+1)^2 ∧
        ∀ B, k ≤ B → ∃ E, Optimal q k h B E ∧
          Below (L q h r) (norm q k E) 1 (r+1) ∧
          Below (norm q k E) (U q h r) 15 (r+1) := by
  refine ⟨name9 hq hh,fun r => ⟨computed r hq hh,upperFloor hq hh (computed r hq hh),
    lowerCeiling hq hh (computed r hq hh)⟩,?_⟩
  intro k hk
  have hk' : 4 ≤ k := by unfold threshold at hk;omega
  obtain ⟨r,a,b⟩ := chooseScale k hk'
  have f : 4*(r+2)^2 ≤ 16*(r+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_two]
    omega
  refine ⟨r,a,Nat.lt_of_lt_of_le b f,?_⟩
  intro B hb
  obtain ⟨E,e⟩ := optimum hq hh (by omega) hb
  exact ⟨E,e,approx hq hh hk a hb e⟩
end Line.Gap
#print axioms Line.Gap.theorem9
#print axioms Line.Gap.accuracy

import Coverage
import Lower

namespace Edits
open Packing

def Optimum (k B m : Nat) := Covers k B m ∧ ∀ t, Covers k B t → m ≤ t

theorem least {p : Nat → Prop} (n : Nat) (h : p n) :
    ∃ a, p a ∧ ∀ t, p t → a ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ t, t < n ∧ p t
    · obtain ⟨t,a,b⟩ := e
      exact ih t a b
    · exact ⟨n,h,fun t ht => Nat.le_of_not_gt (fun lt => e ⟨t,lt,ht⟩)⟩

/-- Theorem 8. The inequalities are multiplied by five to avoid rounding. -/
theorem theorem8 (k B : Nat) (hk : 2 ≤ k) (hb : k ≤ B) :
    ∃ m, Optimum k B m ∧
      ((2^k : Nat) : Int) + bonus k + 5 ≤ 5*(m : Int) ∧
      m ≤ 1 + 2^(k-2) ∧ 5*m ≤ 2^k + 5*D k := by
  obtain ⟨x,a,f⟩ := single k B hk hb
  obtain ⟨y,b,g⟩ := walkUpper k B hk hb
  obtain ⟨m,h,e⟩ := least (p:=Covers k B) x a
  have := e y b
  have := overhead_le k hk
  exact ⟨m,⟨h,e⟩,lower hk h,Nat.le_trans (e x a) f,by omega⟩

theorem binom (n : Nat) : 2*C2 n + n = n^2 ∧ 6*C3 n + 3*n^2 = n^3+2*n ∧
    24*C4 n + 6*n^3+6*n = n^4+11*n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [C2,C3,C4]
    grind

theorem overhead_poly (k : Nat) (hk : 2 ≤ k) :
    12*overhead k = 9*k^4 + 38*k^3 + 51*k^2 + 22*k + 24 := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
  simp only [overhead, Nat.add_sub_cancel,lc,C3,C2]
  obtain ⟨a,b,c⟩ := binom n
  have a' := congrArg (fun x => n*x) a
  have b' := congrArg (fun x => n*x) b
  dsimp only at a' b'
  grind

theorem quartic {k B m : Nat} (hk : 2 ≤ k) (hb : k ≤ B) (opt : Optimum k B m) :
    2^k ≤ 5*m ∧ 5*m ≤ 2^k + 60*k^4 := by
  have lo := lower hk opt.1
  have cb : -1 ≤ bonus k := by
    simp only [bonus,corr]
    repeat' split <;> omega
  obtain ⟨y,b,g⟩ := walkUpper k B hk hb
  have := opt.2 y b
  have a := overhead_poly k hk
  have c : k^3 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have d : k^2 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : k ≤ k^4 := by simpa using Nat.pow_le_pow_right (n:=k) (by omega) (show 1 ≤ 4 by decide)
  omega

theorem eventually_pow (k : Nat) (hk : 32 ≤ k) : k^5 ≤ 2^k := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+32 := ⟨k-32,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+32 = n+32+1 by omega,Nat.pow_succ 2]
    have p : (n+32+1)^5 ≤ (n+32)^5*2 := by
      have u := Nat.pow_le_pow_left (show 32*(n+32+1) ≤ 33*(n+32) by omega) 5
      rw [Nat.mul_pow,Nat.mul_pow] at u
      omega
    omega

/-- For each positive accuracy denominator t, the relative excess over
2^k / 5 is at most 1/t uniformly in B once k >= 60*t. -/
theorem limit8 (t : Nat) (ht : 0 < t) (k B : Nat) (hk : 60*t ≤ k) (hb : k ≤ B) :
    ∃ m, Optimum k B m ∧ 2^k ≤ 5*m ∧ t*(5*m) ≤ t*2^k + 2^k := by
  obtain ⟨m,opt,_⟩ := theorem8 k B (by omega) hb
  obtain ⟨a,b⟩ := quartic (by omega) hb opt
  have c := Nat.mul_le_mul_left t b
  have d := Nat.mul_le_mul_right (k^4) hk
  have e := eventually_pow k (by omega)
  refine ⟨m,opt,a,?_⟩
  rw [Nat.mul_add] at c
  rw [show t*(60*k^4) = 60*t*k^4 by grind] at c
  rw [show k*k^4 = k^5 by grind] at d
  omega
end Edits

#print axioms Edits.theorem8
#print axioms Edits.overhead_poly
#print axioms Edits.quartic
#print axioms Edits.limit8

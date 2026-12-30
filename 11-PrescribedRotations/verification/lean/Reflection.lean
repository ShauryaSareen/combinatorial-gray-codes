import Finite
namespace DD
/-! A separate interpretation check for the inverse rank. Appending the
reflected list after prefixing by one reverses ranks in the second half. -/
theorem value_bound (x : W) (n : Nat) : value x n < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value,Nat.pow_succ]
    cases P x (n+1) <;> simp <;> omega

theorem reflect_zero (x : W) (a : x 0=false) (n : Nat) :
    value x (n+1) = value (R x 1) n := by
  induction n with
  | zero => simp [value,P,a]
  | succ n ih =>
    have t := pa x 1 (n+1)
    rw [Nat.add_comm 1 (n+1),show P x 1=false by simp [P,a]] at t
    simp only [value] at ih ⊢
    rw [ih,t]; simp

theorem reflect_one (x : W) (a : x 0=true) (n : Nat) :
    value x (n+1)+1+value (R x 1) n = 2^(n+1) := by
  induction n with
  | zero => simp [value,P,a]
  | succ n ih =>
    have t := pa x 1 (n+1)
    rw [Nat.add_comm 1 (n+1),oneP a] at t
    simp only [value] at ih ⊢
    rw [t,Nat.pow_succ _ (n+1)]
    cases P (R x 1) (n+1) <;> simp <;> omega

theorem reflected (x : W) (n : Nat) : value x (n+1) =
    if x 0 then 2^(n+1)-1-value (R x 1) n else value (R x 1) n := by
  cases e : x 0 with
  | false => exact reflect_zero x e n
  | true =>
    have := reflect_one x e n
    simp only [if_true]; omega
end DD

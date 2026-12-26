import Foundation
namespace Voltage
-- Traverse a segment of consecutive H vertices. Alternating signs are
-- encoded by the recurrence. The second function doubles the hit at i.
def alt : Nat → Int → Int
| 0, _ => 0
| n+1, a => a + alt n (-a)
def changed : Nat → Nat → Int → Int
| 0, _, _ => 0
| n+1, 0, a => 2*a + alt n (-a)
| n+1, i+1, a => a + changed n i (-a)

theorem zero (k : Nat) (a : Int) : alt (2*k) a = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,alt,alt,Int.neg_neg,ih]
    omega

theorem perturb (n i : Nat) (a : Int) (hi : i < n) :
    changed n i a = alt n a + a ∨ changed n i a = alt n a - a := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => left; rw [changed,alt]; omega
    | succ i =>
      have := ih i (-a) (by omega)
      rw [changed,alt]
      omega

theorem joined (p q i : Nat) (a b : Int) (hi : i < 2*q) (hb : b = 1 ∨ b = -1) :
    alt (2*p) a + changed (2*q) i b = 1 ∨
    alt (2*p) a + changed (2*q) i b = -1 := by
  have h := perturb (2*q) i b hi
  rw [zero] at h
  rw [zero]
  omega
#print axioms joined
end Voltage

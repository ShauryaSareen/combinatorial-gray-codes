import Multiplier
/-! Exact arithmetic for the length range not decided by the
    bound on the number of occupied parent classes. -/
namespace Small
open Multiplier
set_option maxHeartbeats 900000

theorem oddPower {p : Nat} (odd : p%2=1) (k : Nat) : (p^k)%2=1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,odd]

theorem range {p a : Nat} (hp : Multiplier.PrimeDiv p) (odd : p%2=1)
    (ha : 2≤a) (small : 2*p^a ≤ 4*(4*p)) :
    a=2 ∧ (p=3 ∨ p=5 ∨ p=7) := by
  have large := hp.1
  have pos : 0<p := by omega
  have l : p^(a-1) ≤ 8 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [←Nat.pow_succ,show (a-1).succ=a by omega]
    omega
  have u := Nat.pow_le_pow_right pos (show 1≤a-1 by omega)
  rw [Nat.pow_one] at u
  have a2 : a=2 := by
    by_cases eq : a=2
    · exact eq
    have h := Nat.le_trans (Nat.pow_le_pow_left (show 3≤p by omega) 2)
      (Nat.pow_le_pow_right pos (show 2≤a-1 by omega))
    omega
  omega

theorem cases {p a b q : Nat} (hp : Multiplier.PrimeDiv p) (odd : p%2=1)
    (ha : 2≤a) (hb : a≤b) (hq : q%2=1) (small : 2*p^a ≤ 4*(4*p))
    (lo : 2^5 * (2^(2*p^a)/(2^5*p)*p) < 4*p^b*q)
    (hi : 4*p^b*q ≤ 2^(2*p^a)) : 2*p^a=18 ∧ 4*p^b*q=262116 := by
  obtain ⟨rfl',r⟩ := range hp odd ha small
  subst a
  let m := p^(b-2)*q
  have oddm : m%2=1 := by unfold m;rw [Nat.mul_mod,oddPower odd,hq]
  have split : 4*p^b*q=4*p^2*m := by
    unfold m
    rw [←Nat.mul_assoc (4*p^2),Nat.mul_assoc 4 (p^2) (p^(b-2)),←Nat.pow_add,show 2+(b-2)=b by omega]
  rw [split] at lo hi ⊢
  rcases r with rfl|rfl|rfl <;> omega
end Small
#check @Small.cases
#print axioms Small.cases

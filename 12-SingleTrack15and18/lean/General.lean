import Exclusion
import Small
import Dense
namespace STGC
open Net Multiplier

def F (n k r : Nat) := 2^k * (2^(n-k)%r)

theorem deficit {n k P r : Nat} (hk : k≤n)
    (b : P ≤ 2^k * (2^n/(2^k*r)*r)) : F n k r ≤ 2^n-P := by
  have eq : 2^n = 2^k * 2^(n-k) := by rw [←Nat.pow_add,Nat.add_sub_of_le hk]
  rw [eq, Nat.mul_div_mul_left _ _ (by exact Nat.pow_pos (by decide : 0<2))] at b
  have e := congrArg (fun a => 2^k * a) (Nat.mod_add_div (2^(n-k)) r)
  dsimp only at e
  rw [Nat.mul_add,Nat.mul_comm r,←eq] at e
  unfold F
  omega

theorem density {p k a q r d j K : Nat}
    (hp : PrimeDiv p) (odd : p%2=1) (hr : p.Coprime r)
    (hd : 0<d) (hq : 0<q) (cop : q.Coprime (r*p^a))
    (hk : K ≤ r*p^a) (big : (K-1)*(d*p^j)<r*p^a)
    (c : Attains (r*p^a) (d*p^(k+j)*q)) :
    F (r*p^a) K (p^j) ≤ 2^(r*p^a)-d*p^(k+j)*q :=
  deficit hk (Dense.general hp odd hr hd hq cop big c)

theorem five {p a b q : Nat} (hp : PrimeDiv p) (odd : p%2=1)
    (ha : 2≤a) (hb : a≤b) (oq : q%2=1) (cop : q.Coprime (2*p^a))
    (c : Attains (2*p^a) (4*p^b*q)) :
    F (2*p^a) 5 p ≤ 2^(2*p^a)-4*p^b*q := by
  have lp : 3≤p := by have := hp.1; omega
  have ln : 9 ≤ p^a := Nat.le_trans (Nat.pow_le_pow_left lp 2)
      (Nat.pow_le_pow_right (by omega) ha)
  apply deficit (by omega)
  by_cases big : 4*(4*p)<2*p^a
  · cases b with
    | zero => omega
    | succ k => exact Dense.bound hp odd (by omega) cop big c
  apply Nat.le_of_not_gt
  intro g
  obtain ⟨e,h⟩ := Small.cases hp odd ha hb oq (by omega) g (capacity c)
  rw [e,h] at c
  exact exclude262116 c

def seven (n p m q h : Nat) :=
  min (min (min (2^(n/p)) (2^m)) (min (F n m p) (F n p q)))
      (min (F n 5 p) (min (F n h (p^2)) (F n h q)))

theorem theorem2 {p a b q : Nat} (hp : PrimeDiv p) (odd : p%2=1)
    (ha : 2≤a) (hb : a≤b) (hq : PrimeDiv q) (l : 2*p^a < q)
    (c : Attains (2*p^a) (4*p^b*q)) :
    seven (2*p^a) p (p^a) q (p^(a-1)) ≤ 2^(2*p^a)-4*p^b*q := by
  have pos : 0<p^a := Nat.pow_pos (Nat.lt_trans (by decide) hp.1)
  have cop := prime_cop hq (n:=2*p^a) (fun d => Nat.not_le_of_lt l (Nat.le_of_dvd (by omega) d))
  have oq : q%2=1 := by
    by_cases z : q%2=0
    · have := hq.2 2 (Nat.dvd_of_mod_eq_zero z)
      omega
    omega
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _)
    (five hp odd ha hb oq cop c))
end STGC
#check @STGC.density
#check @STGC.five
#check @STGC.theorem2
#print axioms STGC.density
#print axioms STGC.five
#print axioms STGC.theorem2

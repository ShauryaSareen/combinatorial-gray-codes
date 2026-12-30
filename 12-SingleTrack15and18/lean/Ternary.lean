import General
import TrackModel

/- An integer proof of the occupied-residue bound. Average the two
multiplier families 1+6s and 5+6s and descend the ternary tree. -/
namespace Ternary
open Multiplier Net
set_option maxHeartbeats 2400000
variable {F : Nat → Nat} {D M : Nat}

def av (F : Nat → Nat) (M x t : Nat) :=
  sum (fun s => F (t+(1+6*s)*x) + F (t+(5+6*s)*x)) M

theorem flat (p : Per F M) (x : Nat) : Per (av F M x) (6*x) := by
  intro t
  let g := fun s => F (t+(1+6*s)*x) + F (t+(5+6*s)*x)
  have he (s u : Nat) : g (s+u) =
      F (t+6*x*u+(1+6*s)*x) + F (t+6*x*u+(5+6*s)*x) := by
    unfold g
    rw [Nat.mul_add 6,←Nat.add_assoc 1,←Nat.add_assoc 5,Nat.add_mul,Nat.add_mul 5,
        Nat.mul_right_comm 6 u x]
    simp only [Nat.add_mul,Nat.mul_right_comm 6 u x]
    congr 2 <;> omega
  have gp : Per g M := by
    intro s
    rw [he,Nat.mul_comm (6*x) M,Nat.add_right_comm t (M*(6*x)),mulPer p,
      Nat.add_right_comm t (M*(6*x)),mulPer p]
  unfold av
  have a := slide g M gp 1
  simp only [he,Nat.mul_one] at a
  exact a

theorem avPer (p : Per F M) (x : Nat) : Per (av F M x) M := by
  intro t
  unfold av
  apply cntEq
  intro s _
  rw [Nat.add_right_comm t M, mulPerOne, Nat.add_right_comm t M, mulPerOne]
  where mulPerOne (i : Nat) := p i

def hit (m x : Nat) : Nat := (decide (x%m=0)).toNat

theorem localStep {k : Nat} (p : Per F (3^k*3)) (t x : Nat) :
    av F (3^k*3) x t + (3^k*3*hit (3^k) x)*F t +
       (3^k*3*3*hit (3^k*3) x)*F (t+3^k) =
    av F (3^k*3) x (t+3^k) + (3^k*3*hit (3^k) x)*F (t+3^k) +
       (3^k*3*3*hit (3^k*3) x)*F t := by
  by_cases ds : 3^k ∣ x
  · obtain ⟨y,rfl⟩ := ds
    have a (t : Nat) : av F (3^k*3) (3^k*y) t =
        3^k*3 * (F (t+3^k*y)+F (t+3^k*(5*y))) := by
      apply total
      intro i _
      have e (c) : (c+6*i)*(3^k*y) = 3^k*(c*y)+(3^k*3)*(2*i*y) := by
        rw [Nat.add_mul,Nat.mul_left_comm c,show 6=3*2 by rfl]
        ac_rfl
      rw [e,e,←Nat.add_assoc, mulPer p,←Nat.add_assoc,mulPer p,Nat.one_mul]
    rw [a,a]
    have red (t z : Nat) : F (t+3^k*z) = F (t+3^k*(z%3)) := by
      conv => lhs;arg 1;arg 2;arg 2;rw [← Nat.mod_add_div z 3]
      rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,mulPer p]
    simp only [red t y,red t (5*y),red (t+3^k) y, red (t+3^k) (5*y)]
    have g : hit (3^k*3) (3^k*y) = hit 3 y := by
      have h : (3^k*y%(3^k*3)=0) ↔ (y%3=0) :=
        ⟨fun e => Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left
          (Nat.pow_pos (by decide : 0<3)) (Nat.dvd_of_mod_eq_zero e)),
          fun e => Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero e))⟩
      simp only [hit,h]
    rw [g,show hit (3^k) (3^k*y)=1 by simp [hit],Nat.mul_one]
    have cyc : F (t+3^k+3^k*2) = F t := by rw [show t+3^k+3^k*2=t+3^k*3 by omega,p]
    have u : F (t+3^k+3^k) = F (t+3^k*2) := congrArg _ (by omega)
    rcases (show y%3=0 ∧ 5*y%3=0 ∨ y%3=1 ∧ 5*y%3=2 ∨ y%3=2 ∧ 5*y%3=1 by omega) with
      ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
      simp [hit,e,f,u,cyc,Nat.mul_add, Nat.mul_assoc] <;>
      simp only [← Nat.mul_assoc, Nat.mul_right_comm (3^k) 3, Nat.mul_right_comm (3^k) 9] <;> omega
  · have nd : ¬ 3^k*3 ∣ x := fun h => ds (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
    have gd : (6*x).gcd (3^k*3) ∣ 3^k := by
      apply remove_powers (j:=1) prime3 (Nat.dvd_refl _)
      · exact Nat.gcd_dvd_right (6*x) (3^k*3)
      intro h
      have e := Nat.dvd_trans h (Nat.gcd_dvd_left _ _)
      rw [Nat.pow_succ,show 6*x=2*x*3 by omega] at e
      exact ds (((show Nat.Coprime 3 2 by decide).pow_left k).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_right (by decide : 0<3) e))
    have z {m} (h : ¬ m ∣ x) : hit m x=0 := by
      simp [hit,show x%m ≠ 0 from fun e => h (Nat.dvd_of_mod_eq_zero e)]
    obtain ⟨d,hd⟩ := gd
    have q := mulPer (gcdPer (flat p x) (avPer p x)) d
    rw [←hd] at q
    rw [q t];simp [z ds,z nd]

def cnt (n : Nat) (x : Nat → Nat) (m : Nat) := sum (fun i => hit m (x i)) n
def Balance (n : Nat) (x : Nat → Nat) (F : Nat → Nat) (R : Nat) :=
  ∀ c s t, c=1 ∨ c=5 → sum (fun i => F (t+(c+6*s)*x i)) n = R
variable {n R k : Nat} {x : Nat → Nat}

theorem avsum (h : Balance n x F R) (M t : Nat) :
    sum (fun i => av F M (x i) t) n = M*(R+R) := by
  unfold av
  rw [exchange]
  apply total
  intro i _
  rw [cntAdd,h 1 i t (.inl rfl),h 5 i t (.inr rfl)]

theorem cancel {a b x y : Nat} (h : a*x+b*y = a*y+b*x) (ne : x ≠ y) : a=b := by
  have aux {u v : Nat} (lt : u<v) (g : a*u+b*v=a*v+b*u) : a=b := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [hd,Nat.mul_add,Nat.mul_add] at g
    exact Nat.eq_of_mul_eq_mul_right (show 0<d by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · exact aux e h
  · exact aux e h.symm

theorem splitLevel (p : Per F (3^k*3)) (h : Balance n x F R) :
    Per F (3^k) ∨ cnt n x (3^k) = 3*cnt n x (3^k*3) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨t,ne⟩ := Classical.not_forall.mp bad
  have a := cntEq (k:=n) (fun i _ => localStep p t (x i))
  simp only [cntAdd,avsum h] at a
  have s (m z : Nat) (f : Nat → Nat) :
      sum (fun i => m*f i*z) n = m*sum f n*z := by
    simp only [Nat.mul_right_comm m (f _) z,cntFactor];rw [Nat.mul_right_comm]
  simp only [s] at a
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) (by decide : 0<3))
    (by rw [←Nat.mul_assoc (3^k*3) 3]; exact cancel (Nat.add_left_cancel (by simpa only [Nat.add_assoc] using a)) (Ne.symm ne))


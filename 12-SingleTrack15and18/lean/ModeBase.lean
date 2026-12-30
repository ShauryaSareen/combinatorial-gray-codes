import Core
import Mixed

/-! Converting dilation counts into the integer-valued functions required by Mixed. -/
namespace Ex.Code
open Multiplier
variable (C : Code)
def indicator (C : Code) (t : Nat) : Int := (C.b t).toNat
def D (C : Code) (t : Nat) : Int := ((C.b t).toNat : Int) - (C.b (t+324)).toNat
def Bal (C : Code) (m h : Nat) :=
  ∀ x, Mixed.H m C.a x - Mixed.H m C.a (x+h) =
    Mixed.H m C.a (x+87372) - Mixed.H m C.a (x+87372+h)

def delta (u : Nat) (f : Nat → Int) (t : Nat) := f t - f (t+u)
def plus (u : Nat) (f : Nat → Int) (t : Nat) := f t + f (t+u)
def Z (f : Nat → Int) := ∀ t, Mixed.isum (fun k => f (t + 324*k)) 809 = 0
variable {f : Nat → Int}

theorem indicatorPer : Per C.indicator 262116 := by
  intro t
  unfold indicator
  rw [C.bp]

theorem deltaPer {m : Nat} (p : Per f m) (u : Nat) : Per (delta u f) m := by
  intro t
  unfold delta
  rw [Nat.add_right_comm t m u,p,p]

theorem plusPer {m : Nat} (p : Per f m) (u : Nat) : Per (plus u f) m := by
  intro t
  unfold plus
  rw [Nat.add_right_comm t m u,p,p]

theorem triGeneral (k : Nat) (p : Per f ((k+k)+k)) (t : Nat) :
    delta k f t + delta k f (t+k) + delta k f (t+(k+k)) = 0 := by
  unfold delta
  rw [Nat.add_assoc t k k, Nat.add_assoc t (k+k) k, p]
  omega

theorem tri (p : Per f 262116) (t : Nat) :
    delta 87372 f t + delta 87372 f (t+87372) + delta 87372 f (t+174744) = 0 :=
  triGeneral 87372 p t

theorem antisym {s : Nat} (p : Per f (2*s)) (t : Nat) :
    delta 87372 (delta s f) (t+s) = -delta 87372 (delta s f) t := by
  unfold delta
  rw [Nat.add_right_comm t s 87372,show t+s+s=t+2*s by omega,p,
      show t+87372+s+s=t+87372+2*s by omega,p]
  omega

theorem indicator_sum (u : Nat) (pos : 0<u) (cp : u.Coprime 18) (t : Nat) :
    Mixed.isum (fun i => C.indicator (t+u*C.a i)) 18=1 := by
  have aux (n : Nat) : Mixed.isum (fun i => C.indicator (t+u*C.a i)) n=
      (Net.sum (fun i => (C.b (t+u*C.a i)).toNat) n : Int) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Mixed.isum,Net.sum,ih]; simp [indicator]
  rw [aux,b,C.dil u cp pos]
  rfl

theorem indicatorDelta (s : Nat) : Mixed.Til (delta s C.indicator) C.a := by
  intro u pos cp t
  unfold delta
  rw [Mixed.sub,C.indicator_sum u pos cp t]
  simp only [Nat.add_right_comm t (u*_) s, C.indicator_sum u pos cp]
  omega

theorem deltaTil (z : Mixed.Til f C.a) (s : Nat) : Mixed.Til (delta s f) C.a := by
  intro u pos cp t
  unfold delta
  rw [Mixed.sub,z u pos cp t]
  simp only [Nat.add_right_comm t (u*_) s,z u pos cp]
  omega

theorem plusTil (z : Mixed.Til f C.a) (s : Nat) : Mixed.Til (plus s f) C.a := by
  intro u pos cp t
  unfold plus
  rw [Mixed.add,z u pos cp t]
  simp only [Nat.add_right_comm t (u*_) s,z u pos cp]
  omega

theorem zDelta (z : Z f) (s : Nat) : Z (delta s f) := by
  intro t
  unfold delta
  rw [Mixed.sub,z t]
  simp only [Nat.add_right_comm t (324*_) s,z _]
  omega

theorem zPlus (z : Z f) (s : Nat) : Z (plus s f) := by
  intro t
  unfold plus
  rw [Mixed.add,z t]
  simp only [Nat.add_right_comm t (324*_) s,z _]
  omega

theorem Dper : Per C.D 262116 := deltaPer C.indicatorPer 324
theorem Dtil : Mixed.Til C.D C.a := C.indicatorDelta 324
theorem Dz : Z C.D := by
  intro t
  change Mixed.isum (fun k => delta 324 C.indicator (t+324*k)) 809=0
  unfold delta
  rw [Mixed.sub]
  have r := Mixed.shift (fun k => C.indicator (t+324*k)) 809
  simp only [Nat.mul_succ,←Nat.add_assoc,Nat.mul_zero,Nat.add_zero,
    show 324*809=262116 by decide,C.indicatorPer t] at r
  omega

theorem quarterPer {s : Nat} (p : Per f (2*s)) : Per (plus s f) s := by
  intro t
  unfold plus
  rw [show t+s+s=t+2*s by omega,p]
  omega
end Ex.Code

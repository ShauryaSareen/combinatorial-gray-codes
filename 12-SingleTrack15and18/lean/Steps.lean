import Shape
import Mixed
namespace Ex.Code
open Multiplier Mixed
set_option maxHeartbeats 1600000
variable (C : Code) {m h i j : Nat}

theorem stepEq (un : C.Unique m) (e : C.Eqn m h)
    (hi : i<18) (al : ¬ C.mate m h i) :
    ∀ x : Nat, (x%m=(C.a i+87372)%m ∨ x%m=(C.a i+174744)%m ∨ x%m=C.a i%m) →
      (∃ j, j<18 ∧ x%m=C.a j%m) ∧ ∀ j, j<18 → (x+h)%m≠C.a j%m := by
  have ha := C.h1 (x:=C.a i) un hi rfl
  have hb := C.hz (m:=m) (x:=C.a i+h) (fun j hj r => al ⟨j,hj,r⟩)
  have d := e (C.a i)
  have d' := e (C.a i+87372)
  rw [show C.a i+87372+87372=C.a i+174744 by omega] at d'
  intro x ex
  have u : H m C.a x - H m C.a (x+h) = 1 := by
    rcases ex with r|r|r <;>
      rw [Hmod C.a r,Hmod C.a (show (x+h)%m=(_+h)%m from
        (Nat.add_mod x h m).trans ((congrArg (fun n => (n+h%m)%m) r).trans (Nat.add_mod _ h m).symm))] <;> omega
  rcases C.ht (x:=x) un with ⟨p,p'⟩|⟨p,p'⟩ <;>
    rcases C.ht (x:=x+h) un with ⟨q,q'⟩|⟨q,q'⟩ <;> first | exact ⟨p',q'⟩ | omega

theorem headTri (un : C.Unique m) (e : C.Eqn m h)
    (i : Nat) (hi : i<18) (al : ¬ C.mate m h i) :
    C.mate m 87372 i ∧ C.mate m 174744 i :=
  ⟨(C.stepEq un e hi al _ (.inl rfl)).1, (C.stepEq un e hi al _ (.inr (.inl rfl))).1⟩

theorem stable (hm : m=262116 ∨ m=131058) (un : C.Unique m) (e : C.Eqn m h)
    (i j : Nat) (hi : i<18) (_ : j<18) (al : ¬ C.mate m h i)
    (z : C.a i%(m/3)=C.a j%(m/3)) : ¬ C.mate m h j := by
  obtain ⟨_,q⟩ := C.stepEq un e hi al (C.a j) (by rcases hm with rfl|rfl <;> omega)
  rintro ⟨k,hk,e'⟩
  exact q k hk e'

theorem unP : C.Unique 262116 := fun _ _ hi hj e => C.inj hi hj (by omega)
theorem un324 : C.Unique 324 := fun _ _ hi hj e => C.inj hi hj e

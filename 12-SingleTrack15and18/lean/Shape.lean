import Core
import MixedBase

namespace Ex.Code
open Multiplier Mixed
variable (C : Code)
def mate (C:Code) (m h i : Nat) := ∃ j, j<18 ∧ (C.a i+h)%m=C.a j%m
def Unique (m : Nat) := ∀ i j, i<18 → j<18 → C.a i%m=C.a j%m → i=j
def Eqn (m h : Nat) := ∀ x, H m C.a x - H m C.a (x+h) =
    H m C.a (x+87372) - H m C.a (x+87372+h)
def Alone (C : Code) (m i : Nat) := ¬ C.mate m (m/2) i

theorem hz {m x : Nat} (miss : ∀ j, j<18 → x%m ≠ C.a j%m) : H m C.a x = 0 := by
  unfold H
  rw [cntEq (g:=fun _ => 0) (fun i hi => if_neg (Ne.symm (miss i hi))), cntConst]
  simp

theorem h1 {m x : Nat} (un : C.Unique m) {i : Nat} (hi : i<18) (e : x%m=C.a i%m) :
    H m C.a x = 1 := by
  unfold H
  rw [cntEq (g:=fun j => if i=j then 1 else 0) ?_,cntOne hi]
  · rfl
  intro j hj
  by_cases z : i=j
  · subst j; simp [e]
  dsimp only
  rw [if_neg z, if_neg (fun q => z (un i j hi hj (e.symm.trans q.symm)))]

theorem ht {m x : Nat} (un : C.Unique m) :
    (H m C.a x=0 ∧ ∀ j, j<18 → x%m ≠ C.a j%m) ∨
    (H m C.a x=1 ∧ ∃ i, i<18 ∧ x%m=C.a i%m) := by
  by_cases z : ∃ i, i<18 ∧ x%m=C.a i%m
  · obtain ⟨i,hi,e⟩ := z
    exact .inr ⟨C.h1 un hi e,i,hi,e⟩
  have m' : ∀ j, j<18 → x%m ≠ C.a j%m := fun _ hj e => z ⟨_,hj,e⟩
  exact .inl ⟨C.hz m',m'⟩

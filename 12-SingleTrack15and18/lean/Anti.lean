import Shape
import Dichotomy
namespace Ex.Code
open Multiplier

/-- Two transitions separated by 324 either use the same head or,
when the first head has a mate, the second transition must use it. -/
theorem anti (C : Code) (un : C.Unique 131058) (hh : ∀ t, C.D t=C.D (t+131058))
    (neg : ∀ t, C.D t= -C.D (t+65529)) {i j t : Nat} (hi : i<18) (hj : j<18)
    (x : C.b (t+C.a i)=true) (y : C.b (t+324+C.a j)=true) :
    (C.mate 131058 65529 i ↔ C.mate 131058 65529 j) ∧
    (C.mate 131058 65529 i → C.a i%65529=C.a j%65529) := by
  by_cases e : C.a i%131058=C.a j%131058
  · rw [un i j hi hj e]
    exact ⟨Iff.rfl,fun _ => rfl⟩
  have ne : i≠j := fun r => e (by rw [r])
  have dx (k : Nat) (hk : k<18) (z : C.b (t+C.a k)=true) : i=k := by
    obtain ⟨_,_,_,uniq⟩ := C.til t
    exact (uniq i hi x).symm.trans (uniq k hk z)
  have dy (k : Nat) (hk : k<18) (z : C.b (t+324+C.a k)=true) : j=k := by
    obtain ⟨_,_,_,uniq⟩ := C.til (t+324)
    exact (uniq j hj y).symm.trans (uniq k hk z)
  have xi : C.D (t+C.a i)=1 := by
    have f : C.b (t+324+C.a i)=false :=
      Bool.eq_false_iff.mpr (fun z => ne (dy i hi z).symm)
    unfold D
    rw [x,Nat.add_right_comm t (C.a i) 324,f]
    rfl
  have yj : C.D (t+C.a j)= -1 := by
    have f : C.b (t+C.a j)=false := Bool.eq_false_iff.mpr (fun z => ne (dx j hj z))
    unfold D
    rw [f,Nat.add_right_comm t (C.a j) 324,y]
    rfl
  have opp {k l : Nat} (h : (C.a k+65529)%131058=C.a l%131058) :
      C.D (t+C.a k)= -C.D (t+C.a l) := by
    have p : Per C.D 131058 := fun s => (hh s).symm
    rw [neg]
    exact congrArg Neg.neg (Mixed.atMod p (by rw [Nat.add_assoc,Nat.add_mod,h,←Nat.add_mod]))
  have forward (h : C.mate 131058 65529 i) : (C.a i+65529)%131058=C.a j%131058 := by
    obtain ⟨l,hl,h⟩ := h
    have z := opp h
    rw [xi] at z
    have F : C.b (t+324+C.a l)=true := by
      unfold D at z
      rw [Nat.add_right_comm t (C.a l) 324] at z
      cases r : C.b (t+324+C.a l) with
      | true => rfl
      | false => rw [r] at z; simp [Bool.toNat] at z;omega
    rw [dy l hl F]
    exact h
  refine ⟨⟨fun z => ⟨i,hi,?_⟩,?_⟩,fun z => ?_⟩
  · have := forward z
    omega
  · rintro ⟨l,hl,h⟩
    have z := opp h
    rw [yj] at z
    have F : C.b (t+C.a l)=true := by
      unfold D at z
      cases r : C.b (t+C.a l) with
      | true => rfl
      | false => rw [r] at z; simp [Bool.toNat] at z
    rw [dx l hl F]
    exact ⟨j,hj,by omega⟩
  have := forward z
  omega
end Ex.Code
#check @Ex.Code.anti
#print axioms Ex.Code.anti

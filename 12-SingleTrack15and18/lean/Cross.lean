import Tiny
import CrossBase
namespace Ex.Code
open Multiplier Mixed
variable (C : Code)
theorem distinctZ (two : C.Two) (thin : C.Thin) {i j t : Nat}
    (hi : i<18) (hj : j<18) (si : C.Single i)
    (x : C.b (t+C.a i)=true) (y : C.b (t+131058+C.a j)=true) :
    C.a i%809 ≠ C.a j%809 := by
  intro eq
  have sj := (C.link hi hj x y).2.mp si
  have ne := C.otherClass thin hi hj si x y
  have par := active2 C.bp C.one hi hj x y (Nat.add_mod_right _ _).symm
  have lt := C.lt i hi
  let d := 131058+C.a j+(262116-C.a i)
  obtain ⟨dd,de⟩ := startD lt eq par
  have rule (n : Nat) (hn : 7281∣n*d) (hn' : 2∣n*d) : 87372∣n*d := by
    obtain ⟨u,h,e⟩ := C.orbitHits two thin hi si hj sj ne _ x n
    change u%87372=(t+C.a i+n*d)%87372 at e
    exact returnEq e (thin _ _ x h (moveEq (by decide) e (Nat.mod_eq_zero_of_dvd hn))
      (moveEq (by decide) e (Nat.mod_eq_zero_of_dvd hn')))
  have h₃ := loopD dd de rule
  have r := finishD (t:=t) lt h₃
  have z := thin _ _ x y (down (by decide) r) (down (by decide) r)
  exact si ⟨j,hj,finishH z⟩

theorem mark (two : C.Two) (thin : C.Thin) {i j t : Nat}
    (hi : i<18) (hj : j<18) (x : C.b (t+C.a i)=true)
    (y : C.b (t+131058+C.a j)=true) :
    C.Single i ↔ C.a i%809≠C.a j%809 := by
  refine ⟨fun h => C.distinctZ two thin hi hj h x y, ?_⟩
  intro r n
  have q := down (by decide : 809∣262116) ((C.link hi hj x y).1.mp n)
  rw [Nat.add_mod,show 131058%809=0 by decide,Nat.add_zero,Nat.mod_mod] at q
  exact r q

theorem dual (two : C.Two) (thin : C.Thin) {i j t : Nat}
    (hi : i<18) (hj : j<18) (x : C.b (t+C.a i)=true)
    (y : C.b (t+324+C.a j)=true) :
    (C.Single i ↔ C.Single j) ∧ C.a i%809=C.a j%809 := by
  obtain ⟨k,hk,z,_⟩ := C.til (t+131058)
  obtain ⟨l,hl,w,_⟩ := C.til (t+324+131058)
  have p := active809 C.bp C.one hi hj x y (Nat.add_mod_right _ _).symm
  have q := active809 C.bp C.one hk hl z w (by rw [Nat.add_right_comm t 324, Nat.add_mod_right])
  refine ⟨?_,p⟩
  rw [C.mark two thin hi hk x z,C.mark two thin hj hl y w,p,q]

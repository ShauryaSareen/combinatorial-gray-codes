import OrbitAux
import Steps
import Pair
namespace Ex.Code
open Mixed Multiplier
set_option maxHeartbeats 900000

variable (C : Code)
def Single (C : Code) (i : Nat) := ¬ C.mate 262116 131058 i
def Two (C : Code) := ∃ a b, ∀ k, k<18 → C.Single k →
   C.a k%87372=C.a a%87372 ∨ C.a k%87372=C.a b%87372
def Thin (C : Code) := ∀ t u, C.b t=true → C.b u=true → t%7281=u%7281 →
   t%2=u%2 → t%262116=u%262116

theorem monic {i j t : Nat} (hi : i<18) (hj : j<18)
    (x : C.b (t+C.a i)=true) (y : C.b (t+C.a j)=true) : i=j := by
  obtain ⟨_,_,_,e⟩ := C.til t
  exact (e i hi x).symm.trans (e j hj y)

theorem link {i j t : Nat} (hi : i<18) (hj : j<18)
    (x : C.b (t+C.a i)=true) (y : C.b (t+131058+C.a j)=true) :
    (C.mate 262116 131058 i ↔ (C.a i+131058)%262116=C.a j%262116) ∧
    (C.Single i ↔ C.Single j) := by
  have e : C.mate 262116 131058 i ↔ (C.a i+131058)%262116=C.a j%262116 := by
    constructor
    · rintro ⟨k,hk,h⟩
      have f : C.b (t+131058+C.a k)=true :=
        (atMod C.bp (y:=t+C.a i) (by omega)).trans x
      rw [← C.monic hk hj f y,h]
    exact fun e => ⟨j,hj,e⟩
  refine ⟨e,not_congr (e.trans ?_)⟩
  constructor
  · exact fun r => ⟨i,hi,by omega⟩
  rintro ⟨k,hk,h⟩
  have f : C.b (t+C.a k)=true := (atMod C.bp (y:=t+131058+C.a j) (by omega)).trans y
  have := C.monic hk hi f x
  subst k
  omega

theorem otherClass (thin : C.Thin) {i j t : Nat} (_hi : i<18) (hj : j<18)
    (si : C.Single i) (x : C.b (t+C.a i)=true) (y : C.b (t+131058+C.a j)=true) :
    C.a i%87372≠C.a j%87372 := by
  intro q
  have e := thin _ _ x y (by omega) (by omega)
  exact si ⟨j,hj,by omega⟩

theorem orbitHits (two : C.Two) (thin : C.Thin) {i j : Nat}
    (hi : i<18) (si : C.Single i) (hj : j<18) (sj : C.Single j)
    (ne : C.a i%87372≠C.a j%87372) (v : Nat) (hit : C.b v=true) (n : Nat) :
    ∃ u, C.b u=true ∧ u%87372=(v+n*(131058+C.a j+(262116-C.a i)))%87372 := by
  have lt := C.lt i hi
  induction n with
  | zero => exact ⟨v,hit,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,we⟩ := ih
    let t := w+(262116-C.a i)
    have x : C.b (t+C.a i)=true :=
      (atMod C.bp (y:=w) (by unfold t; omega)).trans hw
    obtain ⟨k,hk,y,_⟩ := C.til (t+131058)
    have sk := (C.link hi hk x y).2.mp si
    have neq := C.otherClass thin hi hk si x y
    obtain ⟨a,b,h⟩ := two
    have z : C.a k%87372=C.a j%87372 := by
      have := h i hi si
      have := h j hj sj
      have := h k hk sk
      omega
    refine ⟨_,y,?_⟩
    rw [Nat.succ_mul]
    unfold t
    omega


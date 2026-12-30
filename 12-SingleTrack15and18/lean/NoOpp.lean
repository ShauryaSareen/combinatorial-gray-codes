import Core
import Pair

/-!
If the 809-dilated heads contain an opposite pair, no two changes in a
7281 fibre can differ by 2 modulo 4. A contrary pair has displacement d
with 9d = 131058 modulo the full period. Along d the two possible hits
alternate, contradicting the opposite heads.
-/
namespace Ex.Code
open Multiplier
set_option maxHeartbeats 700000
variable (C : Ex.Code)
def X (t s : Nat) := ∃ i, i<18 ∧ (s+809*C.a i)%262116=t%262116

theorem atHit {t y : Nat} (ht : C.b t=true) (e : y%262116=t%262116) :
    C.b y=true := by rw [←modPer C.bp y,e,modPer C.bp]; exact ht

theorem noNext {s t u d : Nat} (ht : C.b t=true) (hu : C.b u=true)
    (ne : u%262116≠t%262116) (ed : (t+d)%262116=u%262116)
    (x : C.X t s) : ¬C.X t (s+d) := by
  obtain ⟨i,hi,h⟩ := x
  rintro ⟨j,hj,k⟩
  have r : (s+d+809*C.a i)%262116=u%262116 := by
    rw [Nat.add_right_comm,Nat.add_mod,h,←Nat.add_mod,ed]
  obtain ⟨_,_,_,uniq⟩ := (tile_eq (a:=fun i => 809*C.a i) (b:=C.b) (n:=18)).mpr C.pr (s+d)
  have ij := (uniq i hi (C.atHit hu r)).symm.trans (uniq j hj (C.atHit ht k))
  subst j
  exact ne (r.symm.trans k)

theorem cancelMod {x y z : Nat} (h : (x+z)%262116=(y+z)%262116) :
    x%262116=y%262116 := by omega

theorem twoSteps {s t u d : Nat} (ht : C.b t=true) (hu : C.b u=true)
    (ne : u%4≠t%4) (e : u%7281=t%7281) (ed : (t+d)%262116=u%262116)
    (step : (2*d)%29124=0) (x : C.X t s) : C.X t (s+2*d) := by
  have no := C.noNext ht hu (by omega) ed x
  obtain ⟨i,hi,h⟩ := x
  obtain ⟨j,hj,k,_⟩ := (tile_eq (a:=fun i => 809*C.a i) (b:=C.b) (n:=18)).mpr C.pr (s+2*d)
  have z := active9 (a:=fun i => 809*C.a i) (t:=s+2*d) (u:=s) C.bp C.pr hj hi k
      (C.atHit ht h) (by rw [Nat.add_mod,step,Nat.add_zero,Nat.mod_mod])
  have g := Pair.lift809 z
  have r : (s+2*d+809*C.a j)%7281=t%7281 := by
    rw [Nat.add_mod, g, ←Nat.add_mod]
    omega
  rcases Pair.close C.bp C.cnt ht hu e ne _ k r with eq|eq
  · exact ⟨j,hj,eq⟩
  · exfalso
    apply no
    refine ⟨j,hj,cancelMod (z:=d) ?_⟩
    rw [show s+d+809*C.a j+d=s+2*d+809*C.a j by omega,ed]
    exact eq

theorem nineSteps {s t u d : Nat} (ht : C.b t=true) (hu : C.b u=true)
    (ne : u%4≠t%4) (e : u%7281=t%7281) (ed : (t+d)%262116=u%262116)
    (step : (2*d)%29124=0) (x : C.X t s) : ¬C.X t (s+9*d) := by
  have y := fun {v : Nat} => C.twoSteps (s:=v) ht hu ne e ed step
  have z := y (y (y (y x)))
  rw [show s+2*d+2*d+2*d+2*d=s+8*d by omega] at z
  rw [show s+9*d=s+8*d+d by omega]
  exact C.noNext ht hu (by omega) ed z

theorem wrapOpp (x y : Nat) :
    (x+262115*y+y)%262116=x%262116 := by
  rw [show x+262115*y+y=x+262116*y by omega,Nat.add_mul_mod_self_left]

theorem calcD {d : Nat} (a : d%7281=0) (b : d%4=2) :
    (2*d)%29124=0 ∧ (9*d)%262116=131058 := by
  have q : (d/7281)%4=2 := by omega
  have h : d=14562+29124*(d/7281/4) := by omega
  rw [h]
  constructor <;> omega

theorem wrapA {s d x : Nat} (hd : (9*d)%262116=131058) :
    (s+9*d+809*(x+131058))%262116=(s+809*x)%262116 := by
  rw [show s+9*d+809*(x+131058)=s+809*x+(9*d+809*131058) by omega]
  have drop : (9*d+809*131058)%262116=0 := by rw [Nat.add_mod,hd]
  rw [Nat.add_mod,drop,Nat.add_zero,Nat.mod_mod]

theorem noOpp {i j t u : Nat} (hi : i<18) (hj : j<18)
    (h : (C.a i+131058)%324=C.a j%324)
    (ht : C.b t=true) (hu : C.b u=true)
    (r : t%7281=u%7281) (opp : (t+2)%4=u%4) : False := by
  let d := u+262115*t
  let s := t+262115*(809*C.a i)
  have ed : (t+d)%262116=u%262116 := by rw [Nat.add_comm]; exact wrapOpp u t
  have dm : d%7281=0 := by
    unfold d
    rw [Nat.add_mod,Nat.mul_mod,r,←Nat.mul_mod,←Nat.add_mod,
        show u+262115*u=7281*(36*u) by omega,Nat.mul_mod_right]
  have df : d%4=2 := by unfold d; omega
  obtain ⟨st,hd⟩ := calcD dm df
  have hs : (s+809*C.a i)%262116=t%262116 := wrapOpp _ _
  have no := C.nineSteps (d:=d) (s:=s) ht hu (by omega) r.symm ed st ⟨i,hi,hs⟩
  apply no
  refine ⟨j,hj,?_⟩
  have ah : (809*C.a j)%262116=(809*(C.a i+131058))%262116 := by
    rw [show 262116=809*324 by rfl,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]
  rw [Nat.add_mod,ah,←Nat.add_mod,wrapA hd,hs]
end Ex.Code
#check @Ex.Code.noOpp
#print axioms Ex.Code.noOpp

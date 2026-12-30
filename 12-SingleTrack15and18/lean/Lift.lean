import NoOpp
import Steps
import ProjGroups
namespace Ex.Code
open Multiplier Mixed
set_option maxHeartbeats 1200000
variable (C : Code)

theorem notOpp (he : ∀ t, ((C.b t).toNat : Int) - (C.b (t+324)).toNat =
    ((C.b (t+131058)).toNat : Int) - (C.b (t+131058+324)).toNat) :
    ∀ i, i<18 → ¬ C.mate 324 131058 i := by
  rintro i hi ⟨j,hj,r⟩
  have no (t) (x : C.b t=true) (y : C.b (t+131058)=true) : False :=
    C.noOpp hi hj r x y (by omega) (by omega)
  apply C.nz
  intro t
  have n := no t
  have m := no (t+324)
  rw [Nat.add_right_comm t 324] at m
  have p := he t
  clear he r
  cases e : C.b t <;> cases f : C.b (t+324) <;>
    cases g : C.b (t+131058) <;> cases h : C.b (t+131058+324) <;>
    simp_all only [Bool.toNat_true,Bool.toNat_false,Int.natCast_zero,Int.natCast_one,
      Bool.false_eq_true, true_implies, false_implies] <;> omega

theorem uniqH324 (np : ∀ i, i<18 → ¬ C.mate 324 131058 i) {i j : Nat} (hi : i<18) (hj : j<18) (e : C.a i%162=C.a j%162) : i=j := by
  by_cases h : C.a i%324=C.a j%324
  · exact C.inj hi hj h
  exact False.elim (np i hi ⟨j,hj,by omega⟩)

theorem subMod {x y m n : Nat} (d : m∣n) (e : x%n=y%n) : x%m=y%m := by
  rw [← Nat.mod_mod_of_dvd x d,e,Nat.mod_mod_of_dvd y d]

theorem uniqH (np : ∀ i, i<18 → ¬ C.mate 324 131058 i) : C.Unique 131058 :=
  fun _ _ hi hj h => C.uniqH324 np hi hj (subMod (by decide : 162∣131058) h)

theorem remHalf (u : Nat) (l : u<262116) : u=u%131058 ∨ u=u%131058+131058 := by
  by_cases h : u<131058
  · exact .inl (Nat.mod_eq_of_lt h).symm
  rw [Nat.mod_eq_sub_mod (by omega : 131058 ≤ u),Nat.mod_eq_of_lt (by omega : u-131058<131058)]
  omega

theorem combineMod {x y : Nat} (e : x%131058=y%131058) (f : x%324=y%324) :
    x%262116=y%262116 := by
  have h := subMod (by decide : 4∣324) f
  have u := remHalf (x%262116) (Nat.mod_lt _ (by decide))
  have v := remHalf (y%262116) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mod_of_dvd _ (by decide : 131058∣262116),e] at u
  rw [Nat.mod_mod_of_dvd _ (by decide : 131058∣262116)] at v
  have k : x%262116%4=y%262116%4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 4∣262116),Nat.mod_mod_of_dvd _ (by decide : 4∣262116),h]
  suffices ∀ a b c : Nat, (a=c ∨ a=c+131058) → (b=c ∨ b=c+131058) → a%4=b%4 → a=b from
    this _ _ _ u v k
  clear h e f u v k
  intro a b c s t r
  omega

theorem lifts (np : ∀ i, i<18 → ¬ C.mate 324 131058 i)
    (r : C.Eqn 324 131058 ∨ Per C.b 131058) :
    Per C.b 131058 ∨ ∀ i, i<18 → ∀ d, d=87372 ∨ d=174744 →
      C.mate 131058 d i → C.mate 262116 d i := by
  rcases r with r|r
  · right
    rintro i hi d hd ⟨j,hj,e⟩
    have z := C.headTri C.un324 r i hi (np i hi)
    have y : C.mate 324 d i := by rcases hd with rfl|rfl; exact z.1; exact z.2
    obtain ⟨k,hk,ek⟩ := y
    have eq : k=j := C.uniqH324 np hk hj ((subMod (by decide : 162∣324) ek).symm.trans (subMod (by decide : 162∣131058) e))
    subst k
    exact ⟨j,hj,combineMod e ek⟩
  · exact .inl r

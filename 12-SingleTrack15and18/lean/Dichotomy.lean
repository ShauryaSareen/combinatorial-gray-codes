import ModeBase
import PairsMode

namespace Ex.Code
open Multiplier
variable (C : Code)
set_option maxHeartbeats 1800000

theorem indicatorInj (t u : Nat) (h : C.indicator t=C.indicator u) : C.b t=C.b u := by
  unfold indicator at h
  cases ht : C.b t <;> cases hu : C.b u <;> simp_all [Bool.toNat]

theorem noMode {f : Nat → Int} (h : ¬∃ t, delta 87372 f t ≠ 0) (t : Nat) :
    f (t+87372)=f t := by
  have r : delta 87372 f t=0 := Classical.byContradiction (fun z => h ⟨t,z⟩)
  unfold delta at r
  omega

theorem raw (C : Code) : C.Bal 324 131058 ∨ Multiplier.Per C.b 131058 := by
  by_cases h : ∃ t, delta 87372 (delta 131058 C.indicator) t ≠ 0
  · left
    have p := deltaPer C.indicatorPer 131058
    have anti := antisym (s:=131058) C.indicatorPer
    have r := Mixed.pureFull (g:=delta 87372 (delta 131058 C.indicator))
      (deltaPer p 87372) anti (tri p) (C.deltaTil (C.indicatorDelta _) _) h
    intro x
    rw [show x+87372+131058=x+218430 by omega]
    exact r x
  right
  intro t
  exact (C.indicatorInj t _ (PairsMode.raw C.bp C.pr C.cnt (noMode h) t)).symm

theorem firstMode (C : Code) : C.Bal 262116 131058 ∨ (∀ t, C.D t=C.D (t+131058)) := by
  by_cases h : ∃ t, delta 87372 (delta 131058 C.D) t ≠ 0
  · left
    have p := deltaPer C.Dper 131058
    have anti := antisym (s:=131058) C.Dper
    have r := Mixed.full (g:=delta 87372 (delta 131058 C.D))
      (deltaPer p 87372) anti (tri p) (zDelta (zDelta C.Dz _) _)
      (C.deltaTil (C.deltaTil C.Dtil _) _) h
    intro x
    rw [show x+87372+131058=x+218430 by omega]
    exact r x
  exact .inr (PairsMode.diff C.bp C.pr C.cnt (noMode h))

theorem secondMode (hh : ∀ t, C.D t=C.D (t+131058)) : C.Bal 131058 65529 := by
  have h : ∃ t, delta 87372 (delta 65529 C.D) t ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    apply C.nz
    intro t
    have z : C.D t=0 := PairsMode.quarter C.bp C.pr C.cnt hh (noMode bad) t
    apply C.indicatorInj
    change C.indicator t - C.indicator (t+324)=0 at z
    omega
  have p := deltaPer C.Dper 65529
  have anti := antisym (f:=C.D) (s:=65529) (fun t => (hh t).symm)
  have r := Mixed.half (g:=delta 87372 (delta 65529 C.D))
    (deltaPer p 87372) anti (tri p) (zDelta (zDelta C.Dz _) _)
    (C.deltaTil (C.deltaTil C.Dtil _) _) h
  intro x
  rw [show x+87372+65529=x+152901 by omega]
  exact r x

theorem Dbound (t : Nat) :
    -1 ≤ C.D t+C.D (t+87372)+C.D (t+174744) ∧
    C.D t+C.D (t+87372)+C.D (t+174744) ≤ 1 := by
  have a := PairsMode.bound C.bp C.pr C.cnt t
  have b := PairsMode.bound C.bp C.pr C.cnt (t+324)
  rw [Nat.add_right_comm t 324 87372,Nat.add_right_comm t 324 174744] at b
  unfold D
  unfold PairsMode.B at a b
  omega

theorem thirdMode (hh : ∀ t, C.D t=C.D (t+131058)) :
    (∀ t, C.D t = -C.D (t+65529)) ∨
    (∀ x, Mixed.H 65529 C.a x = Mixed.H 65529 C.a (x+87372)) := by
  by_cases h : ∃ t, delta 87372 (plus 65529 C.D) t ≠ 0
  · right
    have p := plusPer C.Dper 65529
    have st := quarterPer (f:=C.D) (s:=65529) (fun t => (hh t).symm)
    exact Mixed.quarter (g:=delta 87372 (plus 65529 C.D))
      (deltaPer p 87372) (deltaPer st _) (tri p) (zDelta (zPlus C.Dz _) _)
      (C.deltaTil (C.plusTil C.Dtil _) _) h
  left
  intro t
  have a := C.Dbound t
  have b := C.Dbound (t+65529)
  have e := noMode h t
  have r := noMode h (t+87372)
  rw [show t+87372+87372=t+174744 by omega] at r
  rw [Nat.add_right_comm t 65529 87372,Nat.add_right_comm t 65529 174744] at b
  unfold plus at e r
  omega

theorem branch (C : Code) :
    C.Bal 262116 131058 ∨ C.Bal 131058 65529 ∧ (∀ t, C.D t = C.D (t+131058)) ∧
    ((∀ t, C.D t = -C.D (t+65529)) ∨ (∀ x, Mixed.H 65529 C.a x = Mixed.H 65529 C.a (x+87372))) := by
  rcases C.firstMode with b|hh
  · exact .inl b
  exact .inr ⟨C.secondMode hh,hh,C.thirdMode hh⟩
end Ex.Code

#check @Ex.Code.raw
#check @Ex.Code.branch
#print axioms Ex.Code.raw
#print axioms Ex.Code.branch

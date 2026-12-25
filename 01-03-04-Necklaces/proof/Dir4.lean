import Facts4
/-! Directions used by the connectivity proof, and the position of every other piece start. -/
open DD Flux
open Opus03 (Valid better)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Board4
variable {n mm : Nat} {k : Nat×Nat} {p x y : Z}
/-- the odd end of a last-letter cut comes first -/
theorem cu_dir (n17 : 17≤n) (o : n=2*mm+1) (a : Cu n k p x y) : better true 0 y x ∨ (x=mLo n ∧ y=mHi n) := by
  cases a <;> rename_i ek ep ex ey <;> subst ek ep ex ey <;>
    first
      | exact .inr ⟨rfl,rfl⟩
      | (left; simp [better,Opus03.loop] <;> omega)
      | (left; simp [better,Opus03.loop]; rw [if_neg (by omega)]; omega)
theorem cu_p12 (n17 : 17≤n) (o : n=2*mm+1) (a : Cu n k p x y) (l : p.length=12) :
    ∃ h, 3≤h ∧ n=6*h+3 ∧ p=wCBA (2*h) ∧ x=[1,2*h-4,1,3,1,2*h,1,2*h-2,1,1] := by
  rcases cu_fwd n17 o a with f|f
  · exfalso
    cases a <;> rename_i ek ep ex ey <;> subst ek ep ex ey <;> (try simp at l) <;>
      (simp [better,Opus03.loop] at f <;> omega)
  · exact f
macro "off5" : tactic => `(tactic| (intro ⟨a,b⟩; simp [better,Opus03.loop,wCAB] at a b <;> omega))
macro "avoid5" : tactic => `(tactic| (refine ⟨?_,?_,?_,?_,?_,?_,?_,fun x x6 xe xn => ?_⟩ <;> off5))
theorem av_sigma (n17 : 17≤n) (o : n=2*mm+1) : Avoid n [n-3,3] := by avoid5
theorem av_mhi (n17 : 17≤n) (o : n=2*mm+1) : Avoid n [n-12,2,1,1,3,1,1,3] := by avoid5
theorem av_xp (n17 : 17≤n) (o : n=2*mm+1) {c : Nat} (c1 : 1≤c) (l : c+1≤mm) : Avoid n [n-3-c,2,c,1] := by avoid5
theorem av_za0 (n17 : 17≤n) (o : n=2*mm+1) : Avoid n [2,n-4,1,1] := by avoid5
theorem av_za (n17 : 17≤n) (o : n=2*mm+1) {h : Nat} (h1 : 1≤h) (l : 2*h+1≤mm) : Avoid n [1,2*h,1,n-4-2*h,1,1] := by avoid5
theorem av_zg (n17 : 17≤n) (o : n=2*mm+1) {h : Nat} (h1 : 1≤h) (l : 2*h+2≤mm) : Avoid n [1,n-3-2*h,1,2*h-1,1,1] := by avoid5
end Board4

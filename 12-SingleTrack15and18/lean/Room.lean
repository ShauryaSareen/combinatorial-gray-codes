import Steps
import ProjGroups
namespace Ex.Code
open Net Multiplier
variable (C : Code)

theorem cap3 {m d : Nat} (un : C.Unique m)
    (hm : (m=262116 ∧ d=87372) ∨ (m=131058 ∧ (d=43686 ∨ d=65529))) (x : Nat) :
    sum (fun i => (decide (C.a i%d=x%d)).toNat) 18 ≤ 3 := by
  let f (i j : Nat) := (decide (C.a i%d=x%d ∧ C.a i%m/d=j)).toNat
  have t (i) : sum (f i) 3 = (decide (C.a i%d=x%d)).toNat := by
    by_cases z : C.a i%d=x%d
    · have r : C.a i%m/d<3 := by
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> omega
      rw [cntEq (g:=fun j => if C.a i%m/d=j then 1 else 0) (by
        intro j _; by_cases e : C.a i%m/d=j <;> simp [f,z,e]),cntOne r]
      simp [z]
    simp [f,z,cntConst]
  rw [← cntEq (f:=fun i => sum (f i) 3) (fun i _ => t i),exchange]
  have l (j) : sum (fun i => f i j) 18 ≤ 1 := by
    apply unique (fun _ _ => Bool.toNat_le _)
    intro a b ha hb z w
    simp at z w
    apply un a b ha hb
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> omega
  have := l 0
  have := l 1
  have := l 2
  change 0 + sum (fun i => f i 0) 18 + sum (fun i => f i 1) 18 + sum (fun i => f i 2) 18 ≤ 3
  omega

theorem room (un : C.Unique 131058) (a b c d : Nat) :
    ∃ i, i<18 ∧ C.a i%43686≠C.a a%43686 ∧ C.a i%43686≠C.a b%43686 ∧
        C.a i%65529≠C.a c%65529 ∧ C.a i%65529≠C.a d%65529 := by
  let M (j i : Nat) := if j=0 then decide (C.a i%43686=C.a a%43686)
      else if j=1 then decide (C.a i%43686=C.a b%43686)
      else if j=2 then decide (C.a i%65529=C.a c%65529)
      else decide (C.a i%65529=C.a d%65529)
  have cap (j) (hj : j<4) : sum (fun i => (M j i).toNat) 18 ≤ 3 := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [M,show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,
        show ¬(3:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,
        show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,if_true,if_false] <;>
      apply C.cap3 un (by decide)
  obtain ⟨i,hi,h⟩ := Proj.outside (by decide : 4*3<18) cap
  exact ⟨i,hi,by simpa [M] using h 0 (by decide),by simpa [M] using h 1 (by decide),
    by simpa [M] using h 2 (by decide),by simpa [M] using h 3 (by decide)⟩

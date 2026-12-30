import FullCase
import HalfCase
import Result18
import Result15

open Net
theorem exclude262116 : ¬ Attains 18 262116 := by
  intro h
  obtain ⟨C⟩ := Ex.reduce18 h
  rcases C.branch with p|⟨e,h,a⟩
  · exact C.caseP p
  · exact C.caseH e h a

theorem optimum18 : Attains 18 262080 ∧ ∀ P, Attains 18 P → P ≤ 262080 := by
  refine ⟨alternative18.1,fun P c => ?_⟩
  rcases alternative18.2 P c with h|rfl
  · exact h
  exact (exclude262116 c).elim

def Optimal (n P : Nat) := Attains n P ∧ ∀ t, Attains n t → t ≤ P
theorem bothOptimal : Optimal 15 32760 ∧ Optimal 18 262080 :=
  ⟨optimum15,optimum18⟩
#check exclude262116
#check optimum15
#check optimum18
#check bothOptimal
#print axioms exclude262116
#print axioms optimum15
#print axioms optimum18
#print axioms bothOptimal

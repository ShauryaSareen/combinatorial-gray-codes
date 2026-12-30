import Bounds
import Cert15
open Net
theorem optimum15 : Attains 15 32760 ∧ ∀ P, Attains 15 P → P ≤ 32760 := by
 refine ⟨C15.attained,fun P c => ?_⟩
 have := capacity c
 have := divides c
 omega
#check optimum15
#print axioms optimum15

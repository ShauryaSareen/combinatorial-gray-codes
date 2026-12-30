import Cert18
import Bounds
open Net
theorem alternative18 : Attains 18 262080 ∧
    ∀ P, Attains 18 P → P ≤ 262080 ∨ P = 262116 := by
 refine ⟨C18.attained,fun P c => ?_⟩
 have := capacity c
 have := divides c
 omega
#check alternative18
#print axioms alternative18

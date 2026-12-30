import General
open Net Multiplier STGC

theorem upper54 (P : Nat) (h : Attains 54 P) : P ≤ 2^54-136 := by
  have a := capacity h
  have b := divides h
  by_cases e : P ≤ 2^54-136
  · exact e
  have r : P = 4*3^3*166799986198907 := by omega
  rw [r] at h
  have f := five (p:=3) (a:=3) (b:=3) (q:=166799986198907)
    prime3 (by decide) (by decide) (by decide) (by decide) (by decide) h
  exact False.elim ((by decide : ¬ F (2*3^3) 5 3 ≤ 2^(2*3^3)-4*3^3*166799986198907) f)

#check upper54
#print axioms upper54

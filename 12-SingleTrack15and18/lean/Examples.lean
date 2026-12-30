import General
open Net STGC Multiplier
set_option maxHeartbeats 1500000
private theorem prime5 : PrimeDiv 5 := by
  refine ⟨by decide,fun i h => ?_⟩
  have e := Nat.le_of_dvd (by decide : 0<5) h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide
private theorem prime7 : PrimeDiv 7 := by
  refine ⟨by decide,fun i h => ?_⟩
  have e := Nat.le_of_dvd (by decide : 0<7) h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem upperScan54 (P : Nat) (h : Attains 54 P) : P ≤ 2^54-136 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=18014398509481956
  · rw [e0] at h
    have z := density (p:=3) (r:=2) (a:=3) (d:=4) (k:=2) (j:=1) (q:=166799986198907) (K:=5)
      (prime3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 54 5 3 ≤ 2^54-18014398509481956) z)
  omega
#print axioms upperScan54

theorem upperScan75 (P : Nat) (h : Attains 75 P) : P ≤ 2^75-218 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=37778931862957161709500
  · rw [e0] at h
    have z := density (p:=5) (r:=3) (a:=2) (d:=3) (k:=2) (j:=1) (q:=100743818301219097892) (K:=5)
      (prime5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 75 5 5 ≤ 2^75-37778931862957161709500) z)
  omega
#print axioms upperScan75

theorem upperScan135 (P : Nat) (h : Attains 135 P) : P ≤ 2^135-728 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=43556142965880123323311949751266331066180
  · rw [e0] at h
    have z := density (p:=3) (r:=5) (a:=3) (d:=5) (k:=2) (j:=1) (q:=322638096043556469061569998157528378268) (K:=9)
      (prime3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 135 9 3 ≤ 2^135-43556142965880123323311949751266331066180) z)
  by_cases e1 : P=43556142965880123323311949751266331065910
  · rw [e1] at h
    have z := density (p:=3) (r:=5) (a:=3) (d:=5) (k:=2) (j:=1) (q:=322638096043556469061569998157528378266) (K:=9)
      (prime3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 135 9 3 ≤ 2^135-43556142965880123323311949751266331065910) z)
  omega
#print axioms upperScan135

theorem upperScan147 (P : Nat) (h : Attains 147 P) : P ≤ 2^147-638 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=178405961588244985132285746181186892047843278
  · rw [e0] at h
    have z := density (p:=7) (r:=3) (a:=2) (d:=3) (k:=1) (j:=1) (q:=1213645997198945477090379225722359809849274) (K:=7)
      (prime7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 147 7 7 ≤ 2^147-178405961588244985132285746181186892047843278) z)
  by_cases e1 : P=178405961588244985132285746181186892047842984
  · rw [e1] at h
    have z := density (p:=7) (r:=3) (a:=2) (d:=3) (k:=3) (j:=1) (q:=24768285657121336267150596443313465507128) (K:=7)
      (prime7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 147 7 7 ≤ 2^147-178405961588244985132285746181186892047842984) z)
  omega
#print axioms upperScan147

theorem upperScan162 (P : Nat) (h : Attains 162 P) : P ≤ 2^162-568 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=5846006549323611672814739330865132078623730171660
  · rw [e0] at h
    have z := density (p:=3) (r:=2) (a:=4) (d:=4) (k:=5) (j:=1) (q:=2004803343389441588756769317854983566057520635) (K:=14)
      (prime3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 162 14 3 ≤ 2^162-5846006549323611672814739330865132078623730171660) z)
  omega
#print axioms upperScan162

theorem upperScan189 (P : Nat) (h : Attains 189 P) : P ≤ 2^189-512 := by
  have a := capacity h
  have b := divides h
  by_cases e0 : P=784637716923335095479473677900958302012794430558004313978
  · rw [e0] at h
    have z := density (p:=3) (r:=7) (a:=3) (d:=7) (k:=2) (j:=1) (q:=4151522311763677753859649089423059799009494341576742402) (K:=9)
      (prime3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    exact False.elim ((by decide +kernel : ¬ F 189 9 3 ≤ 2^189-784637716923335095479473677900958302012794430558004313978) z)
  omega
#print axioms upperScan189

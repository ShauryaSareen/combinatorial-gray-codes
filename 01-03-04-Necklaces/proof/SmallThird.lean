import ThirdBand
import Fine7
import Fine9
import Fine11
import Fine13
import Fine15
/-! F1-05. The band r = 3 for every odd n ≥ 7: the board for n ≥ 17, kernel-checked cycles for n = 7, 9, 11, 13, 15. -/
open DD
namespace W1
variable {n r : Nat}

/-- **r = 3 with Property S**, every odd `n ≥ 7`. -/
theorem fine_third (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) : Opus02.FineBand hn 3 := by
  by_cases h : 17≤n
  · exact fine_three hn h odd
  have : n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact Fine7.cycle
  · exact Fine9.cycle
  · exact Fine11.cycle
  · exact Fine13.cycle
  exact Fine15.cycle

/-- The binary band r = 3 is Hamiltonian under one-bit changes for every odd `n ≥ 7`. -/
theorem thirdBand (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) : BandCycle hn 3 := by
  obtain ⟨l,z,s,a,b,t,c⟩ := fine_third hn n7 odd
  exact ⟨l,z,s,a,b,Flux.mono t (fun _ _ => FineAdj.plain),FineAdj.plain c⟩

/-- **The third band over every split.** Odd n≥7, digits 0,...,p+q+1, q odd, p zero or odd. -/
theorem thirdLevels {p q : Nat} (hn : 0<n) (o : n%2=1) (n7 : 7≤n) (po : p=0 ∨ p%2=1) (qo : q%2=1) :
    ∃ a, Ring (Level p q 3) (full hn o) Step a :=
  allBands hn o (by omega) (by omega) po qo (fine_third hn n7 o)

/-- **The bands r = 1, 2, 3 over every alphabet** of size b≥3, for every odd n≥7. -/
theorem firstThree (hn : 0<n) (o : n%2=1) (n7 : 7≤n) (b : Nat) (b3 : 3≤b) (r1 : 1≤r) (r3 : r≤3) :
    ∃ p q a, p+q+2=b ∧ p=(if b%2=1 then 0 else 1) ∧ Ring (Level p q r) (full hn o) Step a := by
  by_cases rr : r=3
  · subst rr
    by_cases h : b%2=1
    · obtain ⟨a,R⟩ := thirdLevels (p:=0) (q:=b-2) hn o n7 (.inl rfl) (by omega)
      exact ⟨0,b-2,a,by omega,by simp [h],R⟩
    obtain ⟨a,R⟩ := thirdLevels (p:=1) (q:=b-3) hn o n7 (.inr rfl) (by omega)
    exact ⟨1,b-3,a,by omega,by simp [h],R⟩
  exact everyAlphabet hn o n7 b b3 (by omega)
end W1

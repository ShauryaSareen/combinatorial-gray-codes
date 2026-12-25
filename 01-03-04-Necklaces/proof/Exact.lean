import SmallThird
import CornerCriterion

/- Combined endpoints for the exact bands. Keep the orientation property at n=5
so that the odd-alphabet split also works at the two smallest widths. -/
namespace Exact
open DD Check Chunk FineCert
private theorem pass {f : Nat → Bool} {k : Nat} (h : allRange f 0 k = true) :
    ∀ i, i < k → f i = true :=
  fun i hi => allRange_sound h i (Nat.zero_le i) (by omega)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
theorem one : Opus02.FineBand (n:=5) (by decide) 1 :=
  cert (S:=[1,3,7,15,11,5]) (m:=2147483646)
    (by decide +kernel) (by decide +kernel) (pass (by decide +kernel))
    (by decide +kernel) (pass (by decide +kernel)) (pass (by decide +kernel)) (by decide +kernel)

theorem two : Opus02.FineBand (n:=5) (by decide) 2 :=
  cert (S:=[3,7,5,11]) (m:=394165992)
    (by decide +kernel) (by decide +kernel) (pass (by decide +kernel))
    (by decide +kernel) (pass (by decide +kernel)) (pass (by decide +kernel)) (by decide +kernel)

variable {n r p q : Nat}
theorem binaryBands (hn : 0<n) (o : n%2=1) (n5 : 5≤n)
    (pos : 1≤r) (small : r≤3) (fit : 2*r<n) : Opus02.FineBand hn r := by
  by_cases a : n=5
  · subst n
    have : r=1 ∨ r=2 := by omega
    rcases this with rfl|rfl
    · exact one
    · exact two
  have n7 : 7≤n := by omega
  have : r=1 ∨ r=2 ∨ r=3 := by omega
  rcases this with rfl|rfl|rfl
  · exact (Opus02.fineBands hn n7 o).1
  · exact (Opus02.fineBands hn n7 o).2
  · exact W1.fine_third hn n7 o
open W1
theorem thresholdBands (hn : 0<n) (o : n%2=1) (n5 : 5≤n)
    (pos : 1≤r) (small : r≤3) (fit : 2*r<n)
    (low : p=0 ∨ p%2=1) (high : q%2=1) :
    ∃ a, Ring (Level p q r) (full hn o) Step a :=
  allBands hn o pos (by omega) low high (binaryBands hn o n5 pos small fit)

/-- Eliminate the internal Plain obligations. -/
private theorem lowCase (h : p=0 ∨ p%2=1) : p=0 ∨ p%2=1 ∧ Plain p := by
  rcases h with z|z
  · exact .inl z
  exact .inr ⟨z, plainAll p (by omega)⟩

theorem pathLift (hn : 0<n) (o : n%2=1) (low : p=0 ∨ p%2=1) (high : q%2=1)
    (base : Tour Bin (full hn o).R (Tame (full hn o) p) (K 0) (K 1)) :
    Tour (Valid (U n) (p+q+1)) (full hn o).R Step (K 0) (K (p+q+1)) :=
  liftPath hn o (lowCase low) ⟨high,plainAll q (by omega)⟩ base

theorem cycleLift (hn : 0<n) (o : n%2=1) (low : p=0 ∨ p%2=1) (high : q%2=1)
    {V : W1.W n → Prop} {a : Nat} (bin : ∀ x, V x → Bin x ∧ ¬Flat x)
    (base : Ring V (full hn o) (fun x y => Step x y ∧ (p=0 → MonoSupport (full hn o) x → Up x y)) a) :
    Ring (Over p q V) (full hn o) Step a :=
  liftRing hn o (lowCase low) ⟨high,plainAll q (by omega)⟩ bin base

theorem everyBase (hn : 0<n) (o : n%2=1) (n5 : 5≤n)
    (pos : 1≤r) (small : r≤3) (fit : 2*r<n) (b : Nat) (b3 : 3≤b) :
    ∃ p q a, p+q+2=b ∧ p=(if b%2=1 then 0 else 1) ∧
      Ring (Level p q r) (full hn o) Step a := by
  by_cases h : b%2=1
  · obtain ⟨a,R⟩ := thresholdBands (p:=0) (q:=b-2) hn o n5 pos small fit (.inl rfl) (by omega)
    exact ⟨0,b-2,a,by omega,by simp [h],R⟩
  obtain ⟨a,R⟩ := thresholdBands (p:=1) (q:=b-3) hn o n5 pos small fit (.inr rfl) (by omega)
  exact ⟨1,b-3,a,by omega,by simp [h],R⟩
end Exact

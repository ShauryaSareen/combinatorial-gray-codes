import Unified

/-! Application 1. The alphabet paths at every odd length follow from the common theorem and the
binary path, by one induction over the alphabet. No condition at intermediate constants is used. -/
namespace W1
variable {n : Nat}

theorem plainOne : Plain 1 := fun hn o => (binary hn o).weak (fun _ _ e => e.1.1)

theorem plainAll (d : Nat) (pos : 1≤d) : Plain d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases a : d=1
    · rw [a];exact plainOne
    intro h o
    rename_i n
    have base := fun p => (binary h o).weak
      (D:=Tame (full h o) p) (fun _ _ e => ⟨e.1,fun _ => e.2⟩)
    have V1 : Valid (U n) 1=Bin (n:=n) := by
      funext w;apply propext;exact ⟨fun v i => (v i).1,fun v i => ⟨v i,fun _ => trivial⟩⟩
    rw [V1] at base
    by_cases g : d%2=0
    · have t := liftPath (p:=0) (q:=d-1) h o (.inl rfl) ⟨by omega,ih _ (by omega) (by omega)⟩ (base 0)
      rwa [show 0+(d-1)+1=d by omega] at t
    have t := liftPath (p:=1) (q:=d-2) h o (.inr ⟨rfl,plainOne⟩) ⟨by omega,ih _ (by omega) (by omega)⟩ (base 1)
    rwa [show 1+(d-2)+1=d by omega] at t

/-- Paths at every odd length and alphabet size b≥2, from 0^n to (b-1)^n. -/
theorem pathsFromLift (h : 0<n) (o : n%2=1) (b : Nat) (v : 2≤b) :
    Tour (Valid (U n) (b-1)) (full h o).R Step (K 0) (K (b-1)) := plainAll (b-1) (by omega) h o
end W1
#print axioms W1.pathsFromLift

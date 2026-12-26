import Cycle
import Sufficiency63
/-! Workstreams 5 and 6 and the sufficiency half of Theorem 3, with nothing assumed. -/
namespace P63.D
open Star

/-- Theorem 3, sufficiency: every admissible relabeling of the right parity, `n = m + 1 ≥ 7`. -/
theorem sufficiency : Sufficiency :=
  P63.Q.sufficiency_of_quotient fun k hk t ht hp =>
    let ⟨l, h⟩ := quotient_cycle (by omega) t ht hp
    ⟨l, 1, h, Or.inl rfl⟩

/-- The same from `n = 6` on. -/
theorem sufficiency_six : ∀ m, 5 ≤ m → ∀ t : Board m, Admissible t → parity t = (m - 1) % 2 →
    ∃ L, ∃ v : Fin L → Board m, IsBalanced v ∧ ShiftInvariant v (twist t) := by
  intro m hm T hT hp
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  refine sufficiency_of_fixed none (some 0) (by simp) ?_ T hT hp
  intro T h h0 o hp
  obtain ⟨t, ht, rfl⟩ := P63.Q.exists_small T h h0 o
  rw [P63.Q.parity_big] at hp
  obtain ⟨l, hq⟩ := quotient_cycle (by omega) t ht (by omega)
  exact P63.Q.quotientLift k (by omega) t ht l 1 hq (Or.inl rfl)
end P63.D
#print axioms P63.D.sufficiency
#print axioms P63.D.sufficiency_six

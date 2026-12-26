import OriginalSymmetry

/-! Final assembly. Every theorem here is CONDITIONAL on the three pieces named in its
hypotheses. `Final.lean` discharges them. -/
namespace P63
open Star

theorem classification_of (small : SmallCases) (suff : Sufficiency) : Classification := by
  intro n hn
  constructor
  · rintro h rfl
    exact small.2.1 h
  · intro h4
    by_cases h7 : 7 ≤ n
    · obtain ⟨t, ht, hp⟩ := exists_admissible (m := n - 1) (by omega)
      obtain ⟨L, v, hv, _⟩ := suff (n - 1) (by omega) t ht hp
      exact ⟨L, v, hv⟩
    · have : n = 3 ∨ n = 5 ∨ n = 6 := by omega
      rcases this with rfl | rfl | rfl
      · exact small.1
      · obtain ⟨L, v, hv, _⟩ := small.2.2.1; exact ⟨L, v, hv⟩
      · obtain ⟨L, v, hv, _⟩ := small.2.2.2; exact ⟨L, v, hv⟩

theorem symmetricExistence_of (small : SmallCases) (suff : Sufficiency) :
    SymmetricExistence := by
  intro n hn
  by_cases h7 : 7 ≤ n
  · obtain ⟨t, ht, hp⟩ := exists_admissible (m := n - 1) (by omega)
    obtain ⟨L, v, hv, hs⟩ := suff (n - 1) (by omega) t ht hp
    exact ⟨L, v, hv, ht.colorTransitive (by omega) hs⟩
  · have : n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl
    · exact small.2.2.1
    · exact small.2.2.2

theorem prescribedSymmetry_of (nec : Necessity) (suff : Sufficiency) : PrescribedSymmetry := by
  intro n hn t ht
  rw [sign_iff, show n - 2 = n - 1 - 1 by omega]
  constructor
  · rintro ⟨L, v, hv, hi⟩
    exact (nec (n - 1) (by omega) t ht L v hv hi).1
  · intro hp
    obtain ⟨L, v, hv, hs⟩ := suff (n - 1) (by omega) t ht hp
    exact ⟨L, v, hv.1, hs.edgeInvariant⟩

theorem invariantBalanced_of (nec : Necessity) : InvariantBalanced :=
  fun n hn t ht L v hv hi => (nec (n - 1) (by omega) t ht L v hv hi).2.2

end P63

import SourceBridge
import SmallCases
import BoardLace
import Quotient63Final
import Direct5

/-! # Final theorems. No hypotheses. -/
namespace P63


/-- Theorem 1: a balanced Hamilton cycle exists exactly when `n ≠ 4` (`n ≥ 3`). -/
theorem classification : Classification := classification_of smallCases D.sufficiency
/-- Theorem 1, symmetric solutions of order `n - 1` for `n ≥ 5`. -/
theorem symmetricExistence : SymmetricExistence := symmetricExistence_of smallCases D.sufficiency
/-- Theorem 3, both directions. -/
theorem prescribedSymmetry : PrescribedSymmetry := prescribedSymmetry_of Q.necessity D.sufficiency
/-- Theorem 3, every invariant Hamilton cycle is balanced. -/
theorem invariantBalanced : InvariantBalanced := invariantBalanced_of Q.necessity

/-- Theorem 3 with its hypothesis relaxed to `n ≥ 6`, both directions and balance. -/
theorem prescribedSymmetry_six : ∀ n, 6 ≤ n → ∀ t : Star.Board (n - 1), Admissible t →
    ((∃ L, ∃ v : Fin L → Star.Board (n - 1), IsHamCycle v ∧ EdgeInvariant v (twist t)) ↔
      sign t = (-1) ^ (n - 2)) ∧
    ∀ L, ∀ v : Fin L → Star.Board (n - 1), IsHamCycle v → EdgeInvariant v (twist t) →
      IsBalanced v := by
  intro n hn t ht
  refine ⟨?_, fun L v hv hi => (Q.necessity_general (by omega) ht hv hi).2.2⟩
  rw [sign_iff, show n - 2 = n - 1 - 1 by omega]
  constructor
  · rintro ⟨L, v, hv, hi⟩
    exact (Q.necessity_general (by omega) ht hv hi).1
  · intro hp
    obtain ⟨L, v, hv, hs⟩ := D.sufficiency_six (n - 1) (by omega) t ht hp
    exact ⟨L, v, hv.1, hs.edgeInvariant⟩

/-! The same in the original terms, for bijections `Fin n → Fin n`. -/
theorem answer : Original.Answer := Original.answer_iff.1 classification
theorem answerExact : Original.AnswerExact := Original.answerExact_of classification
theorem symmetricAnswer : Original.SymmetricAnswer := Original.symmetricAnswer_of symmetricExistence
theorem prescribedAnswer : Original.PrescribedAnswer :=
  Original.prescribedAnswer_of prescribedSymmetry invariantBalanced

#print axioms D.sufficiency
#print axioms Q.necessity
#print axioms smallCases
#print axioms classification
#print axioms exactFrequency
#print axioms symmetricExistence
#print axioms prescribedSymmetry
#print axioms invariantBalanced
#print axioms prescribedSymmetry_six
#print axioms supportedLaceability
#print axioms answer
#print axioms answerExact
#print axioms symmetricAnswer
#print axioms prescribedAnswer
end P63

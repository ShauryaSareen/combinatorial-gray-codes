# Exact final statements

Except for the additional six-letter threshold statement below, these are in `lean/Final.lean`, namespace `P63`, with no hypotheses and only the axioms `propext`, `Classical.choice`, `Quot.sound`. The definitions below are copied from `lean/Original.lean` and `lean/OriginalSymmetry.lean`.

## In the terms of the original question
Arrangements of n letters are bijections `Fin n → Fin n` from position to letter; position 0 is the center.

```lean
def Bijective (x : Fin n → Fin n) : Prop := (∀ a b, x a = x b → a = b) ∧ ∀ b, ∃ a, x a = b

def StarStep (x y : Fin n → Fin n) (i : Fin n) : Prop :=
  i.val ≠ 0 ∧ ∀ z : Fin n, z.val = 0 → y z = x i ∧ y i = x z ∧ ∀ k, k ≠ z → k ≠ i → y k = x k

structure CyclicListing (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n) : Prop where
  long : 3 ≤ L
  bijective : ∀ i, Bijective (w i)
  distinct : ∀ i j, w i = w j → i = j
  complete : ∀ x, Bijective x → ∃ i, w i = x
  step : ∀ i, StarStep (w i) (w (succ i)) (c i)      -- succ (L-1) = 0: the closing step

theorem answer : ∀ n, 3 ≤ n →
  ((∃ L w c, CyclicListing w c ∧ EquallyOften c) ↔ n ≠ 4)

theorem answerExact : ∀ n, 3 ≤ n →
  ((∃ (w : Fin (fact n) → _) c, CyclicListing w c ∧
      ∀ a, a.val ≠ 0 → frequency c a = n * fact (n - 2)) ↔ n ≠ 4)

theorem symmetricAnswer : ∀ n, 5 ≤ n → ∃ L w c σ τ s,
  CyclicListing w c ∧ EquallyOften c ∧ Bijective σ ∧ Bijective τ ∧
  (∀ z, z.val = 0 → σ z = z) ∧
  (∀ a b, a.val ≠ 0 → b.val ≠ 0 → ∃ j, iter σ j a = b) ∧
  (∀ i p, w (plus i s) (σ p) = τ (w i p)) ∧
  (n - 1) * s % L = 0 ∧ ∀ j, 0 < j → j < n - 1 → j * s % L ≠ 0

theorem prescribedAnswer : ∀ n, 7 ≤ n → ∀ t, Bijective t →
  (∃ M N, M ≠ N ∧ t M = M ∧ t N = N) → (∀ x, iter t (n - 1) x = x) →
  ((∃ L w c, CyclicListing w c ∧ Invariant t w) ↔ sgn t = (-1) ^ (n - 2)) ∧
  ∀ L w c, CyclicListing w c → Invariant t w → EquallyOften c
```
Binder types are abbreviated here; the files are authoritative. `Invariant t w` says that rotating the leaves one step and applying `t` to every letter carries each cyclic step to a cyclic step, in either direction. `sgn` counts inversions.

## In the internal model (`lean/Interface.lean`)
`classification : Classification`, `exactFrequency : ExactFrequency`, `symmetricExistence : SymmetricExistence`, `prescribedSymmetry : PrescribedSymmetry`, `invariantBalanced : InvariantBalanced`, `supportedLaceability : SupportedLaceability` (Lemma 2 in full), and `prescribedSymmetry_six` (Theorem 3 with balance, already from n = 6).
`Original.answer_iff : Classification ↔ Answer` proves that the two classification statements are equivalent.

## Permutation statement at the sharp lower bound of the construction

The module SixOriginal imports Final. Its theorem P63.Original.prescribedAnswerSix has exactly the quantifiers and conclusion of prescribedAnswer above, with 6 ≤ n in place of 7 ≤ n. The full type is P63.Original.PrescribedAnswerSix. The proof transports both directions and the automatic balance result through the bijection between boards and ordinary permutations.

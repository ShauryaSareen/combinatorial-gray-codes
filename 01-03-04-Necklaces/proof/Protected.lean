import Terminals
/-! The exact statement of the missing protected-route lemma (Stage 9 fact P1), stated over the
P17 definitions. It is NOT proved here. `pr` marks canonical words (reverse-Gray maxima, as
streams) that avoid the support of every repair job. The conclusion asks for a P17 listing in
which these words keep their original relative order and their original consecutive pairs. -/
namespace DD.Blocks
open DD

/-- Original order: `y ≺ x` means y comes after x in the reverse reflected Gray listing. -/
def ProtectedRoute (n : Nat) (hn : 0<n) : Prop :=
  ∀ pr : W → Prop,
    (∀ w, pr w → Big w ∧ Per w n ∧ ∀ J : Job n, ¬ J.D.Zone J.m w) →
    ∃ l : List (Word n), Code hn ((fun _ => false) :: l ++ [fun _ => true]) ∧
      (∀ x y, pr x → pr y → y ≺ x →
        ∃ i j, i < j ∧ At ((fun _ => false) :: l ++ [fun _ => true]) i (tag n x) ∧
          At ((fun _ => false) :: l ++ [fun _ => true]) j (tag n y)) ∧
      (∀ x y, pr x → pr y → OriginalNext n x y →
        Link (tag n x) (tag n y) ((fun _ => false) :: l ++ [fun _ => true]))
end DD.Blocks
#check @DD.Blocks.ProtectedRoute

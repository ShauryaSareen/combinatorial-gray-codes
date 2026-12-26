import NoFour
import Certified

/-! The finite cases n = 3, 4, 5, 6 of the classification. -/
namespace P63

theorem smallCases : SmallCases :=
  ⟨Small.three, Small.no_four, Small.five, Small.six⟩

#print axioms smallCases
end P63

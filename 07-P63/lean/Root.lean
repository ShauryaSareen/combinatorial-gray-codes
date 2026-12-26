import Branch1
import Branch2
import Branch3
namespace Four
theorem initial (n : Nat) : go (n+1) 0 1 2 3 8 8 8 0 =
    (go n 1 0 2 3 7 8 8 (1 <<< 228) ||
     go n 2 1 0 3 8 7 8 (1 <<< 228) ||
     go n 3 1 2 0 8 8 7 (1 <<< 228)) := by rfl
theorem allStarts : go 24 0 1 2 3 8 8 8 0 = false := by
  rw [initial 23, first1, first2, first3]
  rfl
#print axioms allStarts
end Four

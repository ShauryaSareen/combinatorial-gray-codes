import Neck

namespace Gray06D
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem repq5 : representatives (ring 5) (free (ring 5)) = [1, 3, 5, 7, 11, 15] := by decide +kernel
def q5 : List Nat := [1, 3, 11, 15, 7, 5]
def q5W : List (List Nat) := [[0, 4, 4, 2, 3, 3], [0, 4, 4, 4, 4, 4], [0, 4, 4, 2, 2, 2], [0, 4, 4, 2, 3, 3], [0, 4, 4, 2, 2, 2]]
theorem q5_correct : Universal (ring 5) (free (ring 5)) q5 := by
  constructor
  · rw [repq5]
    apply perm_of_sorted
    decide +kernel
  · apply verifyAll_sound (W := q5W)
    decide +kernel

theorem repq7 : representatives (ring 7) (free (ring 7)) = [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 27, 29, 31, 43, 47, 55, 63] := by decide +kernel
def q7 : List Nat := [1, 9, 19, 3, 7, 15, 11, 27, 31, 63, 55, 23, 47, 43, 21, 29, 13, 5]
def q7W : List (List Nat) := [[0, 4, 0, 0, 0, 6, 6, 6, 6, 5, 5, 5, 4, 4, 5, 5, 5, 5], [0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 5, 5, 6, 6, 6, 6], [0, 4, 0, 0, 0, 6, 6, 6, 6, 5, 5, 5, 4, 4, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 5, 5, 1, 1, 1, 1], [0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 2, 2, 1, 3, 4, 4, 4, 4], [0, 4, 0, 0, 0, 6, 6, 6, 6, 5, 5, 5, 4, 4, 5, 5, 5, 5], [0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 5, 5, 6, 6, 6, 6]]
theorem q7_correct : Universal (ring 7) (free (ring 7)) q7 := by
  constructor
  · rw [repq7]
    apply perm_of_sorted
    decide +kernel
  · apply verifyAll_sound (W := q7W)
    decide +kernel

theorem repq9 : representatives (ring 9) (free (ring 9)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 75, 77, 79, 83, 85, 87, 91, 93, 95, 103, 107, 109, 111, 117, 119, 123, 125, 127, 171, 175, 183, 187, 191, 223, 239, 255] := by decide +kernel
def q9 : List Nat := [1, 5, 37, 83, 109, 111, 223, 255, 239, 175, 61, 125, 191, 63, 31, 15, 47, 39, 117, 183, 171, 43, 35, 51, 103, 57, 87, 119, 55, 53, 107, 187, 59, 123, 127, 95, 79, 75, 91, 27, 19, 3, 7, 23, 11, 45, 13, 29, 21, 85, 93, 77, 41, 9, 25, 17]
def q9W : List (List Nat) := [[0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 8, 8, 8, 5, 5, 5, 5], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 3, 2, 8, 2, 2, 2, 2, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 5, 5, 5, 5, 5, 5, 5, 2, 2, 2, 2], [0, 7, 7, 3, 7, 7, 6, 6, 1, 1, 8, 8, 1, 1, 2, 3, 3, 3, 8, 3, 7, 7, 7, 7, 6, 3, 6, 6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 8, 8, 8, 8, 6, 6, 6, 3, 3, 3, 3], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 0, 0, 0, 7, 7, 7, 4, 4, 4, 4], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 8, 8, 8, 5, 5, 5, 5], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6], [0, 7, 7, 3, 7, 7, 6, 6, 1, 1, 8, 8, 1, 1, 2, 3, 3, 3, 8, 3, 7, 7, 7, 7, 6, 3, 6, 6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 8, 8, 8, 8, 6, 6, 6, 3, 3, 3, 3], [0, 7, 7, 3, 7, 7, 6, 6, 6, 6, 4, 4, 6, 6, 7, 8, 8, 8, 4, 8, 3, 3, 3, 8, 7, 4, 7, 7, 7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 0, 0, 0, 7, 7, 7, 4, 4, 4, 4]]
theorem q9_correct : Universal (ring 9) (free (ring 9)) q9 := by
  constructor
  · rw [repq9]
    apply perm_of_sorted
    decide +kernel
  · apply verifyAll_sound (W := q9W)
    decide +kernel

theorem repq3 : representatives triples (free triples) = [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 57, 59] := by decide +kernel
def q3 : List Nat := [1, 3, 11, 15, 31, 27, 59, 57, 25, 24, 8, 9, 26, 10, 28, 30, 14, 29, 13, 12]
def q3W : List (List Nat) := [[0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 1], [0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 2, 2, 2], [0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 0, 2, 2, 1, 1, 1, 0, 0, 0]]
theorem q3_correct : Universal triples (free triples) q3 := by
  constructor
  · rw [repq3]
    apply perm_of_sorted
    decide +kernel
  · apply verifyAll_sound (W := q3W)
    decide +kernel

theorem reprow5 : representatives (ring 5) whole = [0, 1, 3, 5, 7, 11, 15, 31] := by decide +kernel
def row5 : List Nat := [0, 1, 3, 7, 5, 11, 15, 31]
def row5W : List Nat := [0, 3, 2, 1, 1, 0, 3, 0]
theorem row5_correct : HamiltonPath (ring 5) whole row5 := by
  constructor
  · rw [reprow5]
    apply perm_of_sorted
    decide +kernel
  · apply verifyPath_sound (T := row5W)
    decide +kernel

end Gray06D

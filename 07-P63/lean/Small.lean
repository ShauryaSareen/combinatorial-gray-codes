import Foundation
namespace StarSmall
/-!
Arithmetic certificate check. A word is encoded with the center least
significant in radix n. Seen is indexed by the entire encoding. Counts are
packed in radix 1000, larger than the lengths 120 and 720. The computation
checks both translated transition lists. It does not assert the inductive
construction for n ≥ 7.
-/
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def flip (n x i : Nat) : Nat :=
  let a := x % n
  let p := n^i
  let b := x / p % n
  x - a - b*p + b + a*p

def valid (n initial expected total : Nat) : List Nat → Nat → Nat → Nat → Nat → Bool
| [], x, _, counts, length => x == initial && counts == expected && length == total
| i::is, x, seen, counts, length =>
  if i = 0 ∨ i ≥ n ∨ (seen >>> x) % 2 = 1 then false
  else valid n initial expected total is (flip n x i) (seen + (1 <<< x))
    (counts + 1000^(i-1)) (length+1)

def develop (m s : Nat) (l : List Nat) : List Nat :=
  (List.range m).flatMap fun j => l.map fun i => 1+(i-1+j*s)%m

def seed5 : List Nat := [1, 4, 1, 3, 2, 3, 1, 3, 2, 4, 3, 4, 1, 2, 3, 4, 2, 4, 1, 2, 3, 2, 3, 1, 2, 4, 2, 4, 3, 4]
theorem certificate5 : valid 5 2930 30030030030 120
    (develop 4 1 seed5) 2930 0 0 0 = true := by decide +kernel
#print axioms certificate5
def seed6 : List Nat := [3, 5, 3, 2, 3, 2, 3, 4, 1, 2, 4, 2, 1, 2, 4, 1, 2, 5, 4, 2, 5, 1, 3, 1, 4, 5, 4, 5, 4, 1, 3, 5, 2, 3, 4, 2, 4, 3, 1, 3, 1, 2, 5, 2, 1, 4, 5, 1, 3, 1, 2, 1, 4, 5, 2, 1, 5, 2, 1, 3, 4, 2, 4, 3, 2, 4, 5, 4, 2, 1, 4, 5, 3, 1, 4, 3, 4, 5, 3, 2, 3, 1, 4, 1, 4, 3, 4, 5, 4, 3, 2, 1, 3, 4, 3, 5, 1, 3, 4, 3, 5, 1, 2, 1, 3, 1, 3, 1, 2, 3, 5, 3, 4, 3, 4, 5, 3, 4, 3, 2, 4, 1, 4, 1, 4, 5, 2, 3, 4, 1, 5, 2, 5, 3, 4, 1, 4, 5, 1, 4, 1, 3, 4, 2]
theorem certificate6 : valid 6 44790 144144144144144 720
    (develop 5 3 seed6) 44790 0 0 0 = true := by decide +kernel
#print axioms certificate6
end StarSmall

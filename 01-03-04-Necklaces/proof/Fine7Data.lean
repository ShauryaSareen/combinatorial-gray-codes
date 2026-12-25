import FineCert
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 7. -/
namespace Fine7
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pos : 0 < 7 := by decide
def s0 : List Nat := [7, 29, 13, 43, 21, 23, 19, 27, 11, 15]
def m0 : Nat := 1449127308971656872763072628730161280
def S : List Nat := s0
def m : Nat := m0
end Fine7

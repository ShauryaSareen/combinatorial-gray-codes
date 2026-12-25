import FineCert
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 9. -/
namespace Fine9
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pos : 0 < 9 := by decide
def s0 : List Nat := [7, 29, 13, 15, 11, 27, 59, 123, 79, 95, 31, 63, 55, 51, 25, 75, 73, 77, 41, 57, 35, 53, 61, 45, 171, 85, 37, 83, 19, 39, 103, 119, 117, 125, 93, 183, 91, 219, 109, 111, 107, 187, 87, 175, 47, 43, 21, 23]
def m0 : Nat := 57098526329262068294974640363999496594752304157872502114224631636241304955559129714279992412582658263037732072594705966062634702429456897422847468169344
def S : List Nat := s0
def m : Nat := m0
end Fine9

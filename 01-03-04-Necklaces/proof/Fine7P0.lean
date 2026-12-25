import Fine7Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 7. -/
namespace Fine7
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk0 : maskOK pos s0 m0 = true := by decide +kernel
theorem va0 : allRange (validAt pos 3 S) 0 10 = true := by decide +kernel
theorem ad0 : allRange (stepAt pos S) 0 9 = true := by decide +kernel
theorem cv0 : allRange (coverAt 7 3 m) 0 128 = true := by decide +kernel
end Fine7

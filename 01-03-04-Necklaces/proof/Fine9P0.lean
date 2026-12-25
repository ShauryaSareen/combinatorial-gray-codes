import Fine9Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 9. -/
namespace Fine9
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk0 : maskOK pos s0 m0 = true := by decide +kernel
theorem va0 : allRange (validAt pos 3 S) 0 48 = true := by decide +kernel
theorem ad0 : allRange (stepAt pos S) 0 47 = true := by decide +kernel
theorem cv0 : allRange (coverAt 9 3 m) 0 512 = true := by decide +kernel
end Fine9

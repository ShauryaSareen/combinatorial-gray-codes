import Fine11Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 11. -/
namespace Fine11
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk0 : maskOK pos s0 m0 = true := by decide +kernel
theorem va0 : allRange (validAt pos 3 S) 0 100 = true := by decide +kernel
theorem va1 : allRange (validAt pos 3 S) 100 74 = true := by decide +kernel
theorem ad0 : allRange (stepAt pos S) 0 50 = true := by decide +kernel
theorem ad1 : allRange (stepAt pos S) 50 50 = true := by decide +kernel
theorem ad2 : allRange (stepAt pos S) 100 50 = true := by decide +kernel
theorem ad3 : allRange (stepAt pos S) 150 23 = true := by decide +kernel
theorem cv0 : allRange (coverAt 11 3 m) 0 1024 = true := by decide +kernel
theorem cv1 : allRange (coverAt 11 3 m) 1024 1024 = true := by decide +kernel
end Fine11

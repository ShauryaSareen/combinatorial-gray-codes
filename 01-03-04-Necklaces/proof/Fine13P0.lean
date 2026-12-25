import Fine13Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 13. -/
namespace Fine13
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk0 : maskOK pos s0 m0 = true := by decide +kernel
theorem va0 : allRange (validAt pos 3 S) 0 100 = true := by decide +kernel
theorem va4 : allRange (validAt pos 3 S) 400 100 = true := by decide +kernel
theorem ad1 : allRange (stepAt pos S) 50 50 = true := by decide +kernel
theorem ad5 : allRange (stepAt pos S) 250 50 = true := by decide +kernel
theorem ad9 : allRange (stepAt pos S) 450 50 = true := by decide +kernel
theorem cv0 : allRange (coverAt 13 3 m) 0 1024 = true := by decide +kernel
theorem cv4 : allRange (coverAt 13 3 m) 4096 1024 = true := by decide +kernel
end Fine13

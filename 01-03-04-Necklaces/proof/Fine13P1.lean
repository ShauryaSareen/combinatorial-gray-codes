import Fine13Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 13. -/
namespace Fine13
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk1 : maskOK pos s1 m1 = true := by decide +kernel
theorem va1 : allRange (validAt pos 3 S) 100 100 = true := by decide +kernel
theorem va5 : allRange (validAt pos 3 S) 500 100 = true := by decide +kernel
theorem ad2 : allRange (stepAt pos S) 100 50 = true := by decide +kernel
theorem ad6 : allRange (stepAt pos S) 300 50 = true := by decide +kernel
theorem ad10 : allRange (stepAt pos S) 500 50 = true := by decide +kernel
theorem cv1 : allRange (coverAt 13 3 m) 1024 1024 = true := by decide +kernel
theorem cv5 : allRange (coverAt 13 3 m) 5120 1024 = true := by decide +kernel
end Fine13

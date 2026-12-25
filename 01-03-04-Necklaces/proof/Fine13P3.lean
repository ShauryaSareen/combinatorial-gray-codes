import Fine13Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 13. -/
namespace Fine13
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk3 : maskOK pos s3 m3 = true := by decide +kernel
theorem va3 : allRange (validAt pos 3 S) 300 100 = true := by decide +kernel
theorem ad0 : allRange (stepAt pos S) 0 50 = true := by decide +kernel
theorem ad4 : allRange (stepAt pos S) 200 50 = true := by decide +kernel
theorem ad8 : allRange (stepAt pos S) 400 50 = true := by decide +kernel
theorem ad12 : allRange (stepAt pos S) 600 15 = true := by decide +kernel
theorem cv3 : allRange (coverAt 13 3 m) 3072 1024 = true := by decide +kernel
theorem cv7 : allRange (coverAt 13 3 m) 7168 1024 = true := by decide +kernel
end Fine13

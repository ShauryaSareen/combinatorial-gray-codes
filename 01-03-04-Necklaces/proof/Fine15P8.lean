import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk8 : maskOK pos s8 m8 = true := by decide +kernel
theorem va12 : allRange (validAt pos 3 S) 1200 100 = true := by decide +kernel
theorem ad8 : allRange (stepAt pos S) 400 50 = true := by decide +kernel
theorem ad26 : allRange (stepAt pos S) 1300 50 = true := by decide +kernel
theorem cv0 : allRange (coverAt 15 3 m) 0 1024 = true := by decide +kernel
theorem cv18 : allRange (coverAt 15 3 m) 18432 1024 = true := by decide +kernel
end Fine15

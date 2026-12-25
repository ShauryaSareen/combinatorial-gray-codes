import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk7 : maskOK pos s7 m7 = true := by decide +kernel
theorem va11 : allRange (validAt pos 3 S) 1100 100 = true := by decide +kernel
theorem ad7 : allRange (stepAt pos S) 350 50 = true := by decide +kernel
theorem ad25 : allRange (stepAt pos S) 1250 50 = true := by decide +kernel
theorem ad43 : allRange (stepAt pos S) 2150 23 = true := by decide +kernel
theorem cv17 : allRange (coverAt 15 3 m) 17408 1024 = true := by decide +kernel
end Fine15

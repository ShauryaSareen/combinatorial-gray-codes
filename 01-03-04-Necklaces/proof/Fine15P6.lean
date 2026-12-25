import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk6 : maskOK pos s6 m6 = true := by decide +kernel
theorem va10 : allRange (validAt pos 3 S) 1000 100 = true := by decide +kernel
theorem ad6 : allRange (stepAt pos S) 300 50 = true := by decide +kernel
theorem ad24 : allRange (stepAt pos S) 1200 50 = true := by decide +kernel
theorem ad42 : allRange (stepAt pos S) 2100 50 = true := by decide +kernel
theorem cv16 : allRange (coverAt 15 3 m) 16384 1024 = true := by decide +kernel
end Fine15

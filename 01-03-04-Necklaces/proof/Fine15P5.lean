import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk5 : maskOK pos s5 m5 = true := by decide +kernel
theorem va9 : allRange (validAt pos 3 S) 900 100 = true := by decide +kernel
theorem ad5 : allRange (stepAt pos S) 250 50 = true := by decide +kernel
theorem ad23 : allRange (stepAt pos S) 1150 50 = true := by decide +kernel
theorem ad41 : allRange (stepAt pos S) 2050 50 = true := by decide +kernel
theorem cv15 : allRange (coverAt 15 3 m) 15360 1024 = true := by decide +kernel
end Fine15

import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk9 : maskOK pos s9 m9 = true := by decide +kernel
theorem va13 : allRange (validAt pos 3 S) 1300 100 = true := by decide +kernel
theorem ad9 : allRange (stepAt pos S) 450 50 = true := by decide +kernel
theorem ad27 : allRange (stepAt pos S) 1350 50 = true := by decide +kernel
theorem cv1 : allRange (coverAt 15 3 m) 1024 1024 = true := by decide +kernel
theorem cv19 : allRange (coverAt 15 3 m) 19456 1024 = true := by decide +kernel
end Fine15

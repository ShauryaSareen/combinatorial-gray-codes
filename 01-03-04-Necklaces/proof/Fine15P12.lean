import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk12 : maskOK pos s12 m12 = true := by decide +kernel
theorem va16 : allRange (validAt pos 3 S) 1600 100 = true := by decide +kernel
theorem ad12 : allRange (stepAt pos S) 600 50 = true := by decide +kernel
theorem ad30 : allRange (stepAt pos S) 1500 50 = true := by decide +kernel
theorem cv4 : allRange (coverAt 15 3 m) 4096 1024 = true := by decide +kernel
theorem cv22 : allRange (coverAt 15 3 m) 22528 1024 = true := by decide +kernel
end Fine15

import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk11 : maskOK pos s11 m11 = true := by decide +kernel
theorem va15 : allRange (validAt pos 3 S) 1500 100 = true := by decide +kernel
theorem ad11 : allRange (stepAt pos S) 550 50 = true := by decide +kernel
theorem ad29 : allRange (stepAt pos S) 1450 50 = true := by decide +kernel
theorem cv3 : allRange (coverAt 15 3 m) 3072 1024 = true := by decide +kernel
theorem cv21 : allRange (coverAt 15 3 m) 21504 1024 = true := by decide +kernel
end Fine15

import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk4 : maskOK pos s4 m4 = true := by decide +kernel
theorem va8 : allRange (validAt pos 3 S) 800 100 = true := by decide +kernel
theorem ad4 : allRange (stepAt pos S) 200 50 = true := by decide +kernel
theorem ad22 : allRange (stepAt pos S) 1100 50 = true := by decide +kernel
theorem ad40 : allRange (stepAt pos S) 2000 50 = true := by decide +kernel
theorem cv14 : allRange (coverAt 15 3 m) 14336 1024 = true := by decide +kernel
end Fine15

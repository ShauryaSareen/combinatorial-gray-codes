import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk1 : maskOK pos s1 m1 = true := by decide +kernel
theorem va5 : allRange (validAt pos 3 S) 500 100 = true := by decide +kernel
theorem ad1 : allRange (stepAt pos S) 50 50 = true := by decide +kernel
theorem ad19 : allRange (stepAt pos S) 950 50 = true := by decide +kernel
theorem ad37 : allRange (stepAt pos S) 1850 50 = true := by decide +kernel
theorem cv11 : allRange (coverAt 15 3 m) 11264 1024 = true := by decide +kernel
theorem cv29 : allRange (coverAt 15 3 m) 29696 1024 = true := by decide +kernel
end Fine15

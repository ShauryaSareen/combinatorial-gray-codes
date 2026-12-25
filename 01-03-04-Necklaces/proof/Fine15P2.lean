import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk2 : maskOK pos s2 m2 = true := by decide +kernel
theorem va6 : allRange (validAt pos 3 S) 600 100 = true := by decide +kernel
theorem ad2 : allRange (stepAt pos S) 100 50 = true := by decide +kernel
theorem ad20 : allRange (stepAt pos S) 1000 50 = true := by decide +kernel
theorem ad38 : allRange (stepAt pos S) 1900 50 = true := by decide +kernel
theorem cv12 : allRange (coverAt 15 3 m) 12288 1024 = true := by decide +kernel
theorem cv30 : allRange (coverAt 15 3 m) 30720 1024 = true := by decide +kernel
end Fine15

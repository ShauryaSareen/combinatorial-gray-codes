import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk3 : maskOK pos s3 m3 = true := by decide +kernel
theorem va7 : allRange (validAt pos 3 S) 700 100 = true := by decide +kernel
theorem ad3 : allRange (stepAt pos S) 150 50 = true := by decide +kernel
theorem ad21 : allRange (stepAt pos S) 1050 50 = true := by decide +kernel
theorem ad39 : allRange (stepAt pos S) 1950 50 = true := by decide +kernel
theorem cv13 : allRange (coverAt 15 3 m) 13312 1024 = true := by decide +kernel
theorem cv31 : allRange (coverAt 15 3 m) 31744 1024 = true := by decide +kernel
end Fine15

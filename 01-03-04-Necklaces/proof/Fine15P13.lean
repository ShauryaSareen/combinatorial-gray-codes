import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk13 : maskOK pos s13 m13 = true := by decide +kernel
theorem va17 : allRange (validAt pos 3 S) 1700 100 = true := by decide +kernel
theorem ad13 : allRange (stepAt pos S) 650 50 = true := by decide +kernel
theorem ad31 : allRange (stepAt pos S) 1550 50 = true := by decide +kernel
theorem cv5 : allRange (coverAt 15 3 m) 5120 1024 = true := by decide +kernel
theorem cv23 : allRange (coverAt 15 3 m) 23552 1024 = true := by decide +kernel
end Fine15

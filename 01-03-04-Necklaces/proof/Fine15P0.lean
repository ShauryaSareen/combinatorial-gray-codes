import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk0 : maskOK pos s0 m0 = true := by decide +kernel
theorem va4 : allRange (validAt pos 3 S) 400 100 = true := by decide +kernel
theorem ad0 : allRange (stepAt pos S) 0 50 = true := by decide +kernel
theorem ad18 : allRange (stepAt pos S) 900 50 = true := by decide +kernel
theorem ad36 : allRange (stepAt pos S) 1800 50 = true := by decide +kernel
theorem cv10 : allRange (coverAt 15 3 m) 10240 1024 = true := by decide +kernel
theorem cv28 : allRange (coverAt 15 3 m) 28672 1024 = true := by decide +kernel
end Fine15

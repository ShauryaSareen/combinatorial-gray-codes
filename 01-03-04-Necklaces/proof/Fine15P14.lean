import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem va0 : allRange (validAt pos 3 S) 0 100 = true := by decide +kernel
theorem va18 : allRange (validAt pos 3 S) 1800 100 = true := by decide +kernel
theorem ad14 : allRange (stepAt pos S) 700 50 = true := by decide +kernel
theorem ad32 : allRange (stepAt pos S) 1600 50 = true := by decide +kernel
theorem cv6 : allRange (coverAt 15 3 m) 6144 1024 = true := by decide +kernel
theorem cv24 : allRange (coverAt 15 3 m) 24576 1024 = true := by decide +kernel
end Fine15

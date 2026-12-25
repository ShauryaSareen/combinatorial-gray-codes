import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk10 : maskOK pos s10 m10 = true := by decide +kernel
theorem va14 : allRange (validAt pos 3 S) 1400 100 = true := by decide +kernel
theorem ad10 : allRange (stepAt pos S) 500 50 = true := by decide +kernel
theorem ad28 : allRange (stepAt pos S) 1400 50 = true := by decide +kernel
theorem cv2 : allRange (coverAt 15 3 m) 2048 1024 = true := by decide +kernel
theorem cv20 : allRange (coverAt 15 3 m) 20480 1024 = true := by decide +kernel
end Fine15

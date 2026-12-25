import Fine13Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 13. -/
namespace Fine13
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mk2 : maskOK pos s2 m2 = true := by decide +kernel
theorem va2 : allRange (validAt pos 3 S) 200 100 = true := by decide +kernel
theorem va6 : allRange (validAt pos 3 S) 600 16 = true := by decide +kernel
theorem ad3 : allRange (stepAt pos S) 150 50 = true := by decide +kernel
theorem ad7 : allRange (stepAt pos S) 350 50 = true := by decide +kernel
theorem ad11 : allRange (stepAt pos S) 550 50 = true := by decide +kernel
theorem cv2 : allRange (coverAt 13 3 m) 2048 1024 = true := by decide +kernel
theorem cv6 : allRange (coverAt 13 3 m) 6144 1024 = true := by decide +kernel
end Fine13

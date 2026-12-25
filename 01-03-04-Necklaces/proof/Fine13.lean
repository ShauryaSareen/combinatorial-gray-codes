import Fine13P0
import Fine13P1
import Fine13P2
import Fine13P3
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 13. -/
namespace Fine13
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nd : fresh 0 S = true := by decide +kernel
theorem mk : maskOK pos S m = true := maskOK_append mk0 (maskOK_append mk1 (maskOK_append mk2 (mk3)))
theorem va : ∀ i, i < S.length → (validAt pos 3 S) i = true := by
  have h : Covers (validAt pos 3 S) 616 [(600, 16), (500, 100), (400, 100), (300, 100), (200, 100), (100, 100), (0, 100)] :=
    ⟨rfl,va6,⟨rfl,va5,⟨rfl,va4,⟨rfl,va3,⟨rfl,va2,⟨rfl,va1,⟨rfl,va0,rfl⟩⟩⟩⟩⟩⟩⟩
  have e : S.length = 616 := by decide +kernel
  rw [e];exact covers_sound h
theorem ad : ∀ i, i < S.length - 1 → (stepAt pos S) i = true := by
  have h : Covers (stepAt pos S) 615 [(600, 15), (550, 50), (500, 50), (450, 50), (400, 50), (350, 50), (300, 50), (250, 50), (200, 50), (150, 50), (100, 50), (50, 50), (0, 50)] :=
    ⟨rfl,ad12,⟨rfl,ad11,⟨rfl,ad10,⟨rfl,ad9,⟨rfl,ad8,⟨rfl,ad7,⟨rfl,ad6,⟨rfl,ad5,⟨rfl,ad4,⟨rfl,ad3,⟨rfl,ad2,⟨rfl,ad1,⟨rfl,ad0,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have e : S.length - 1 = 615 := by decide +kernel
  rw [e];exact covers_sound h
theorem cv : ∀ i, i < 2^13 → (coverAt 13 3 m) i = true := by
  have h : Covers (coverAt 13 3 m) 8192 [(7168, 1024), (6144, 1024), (5120, 1024), (4096, 1024), (3072, 1024), (2048, 1024), (1024, 1024), (0, 1024)] :=
    ⟨rfl,cv7,⟨rfl,cv6,⟨rfl,cv5,⟨rfl,cv4,⟨rfl,cv3,⟨rfl,cv2,⟨rfl,cv1,⟨rfl,cv0,rfl⟩⟩⟩⟩⟩⟩⟩⟩
  have e : 2^13 = 8192 := by decide +kernel
  rw [e];exact covers_sound h
theorem closes : fineEdge pos (S.getD (S.length-1) 0, S.getD 0 0) = true := by decide +kernel
/-- The band r = 3 at n = 13 has a one-bit Hamilton cycle in which no spaced word loses a one. -/
theorem cycle : Opus02.FineBand (n:=13) pos 3 := cert (by decide +kernel) nd va mk cv ad closes
end Fine13

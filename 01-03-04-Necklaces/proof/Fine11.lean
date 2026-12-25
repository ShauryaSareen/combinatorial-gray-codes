import Fine11P0
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 11. -/
namespace Fine11
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nd : fresh 0 S = true := by decide +kernel
theorem mk : maskOK pos S m = true := mk0
theorem va : ∀ i, i < S.length → (validAt pos 3 S) i = true := by
  have h : Covers (validAt pos 3 S) 174 [(100, 74), (0, 100)] :=
    ⟨rfl,va1,⟨rfl,va0,rfl⟩⟩
  have e : S.length = 174 := by decide +kernel
  rw [e];exact covers_sound h
theorem ad : ∀ i, i < S.length - 1 → (stepAt pos S) i = true := by
  have h : Covers (stepAt pos S) 173 [(150, 23), (100, 50), (50, 50), (0, 50)] :=
    ⟨rfl,ad3,⟨rfl,ad2,⟨rfl,ad1,⟨rfl,ad0,rfl⟩⟩⟩⟩
  have e : S.length - 1 = 173 := by decide +kernel
  rw [e];exact covers_sound h
theorem cv : ∀ i, i < 2^11 → (coverAt 11 3 m) i = true := by
  have h : Covers (coverAt 11 3 m) 2048 [(1024, 1024), (0, 1024)] :=
    ⟨rfl,cv1,⟨rfl,cv0,rfl⟩⟩
  have e : 2^11 = 2048 := by decide +kernel
  rw [e];exact covers_sound h
theorem closes : fineEdge pos (S.getD (S.length-1) 0, S.getD 0 0) = true := by decide +kernel
/-- The band r = 3 at n = 11 has a one-bit Hamilton cycle in which no spaced word loses a one. -/
theorem cycle : Opus02.FineBand (n:=11) pos 3 := cert (by decide +kernel) nd va mk cv ad closes
end Fine11

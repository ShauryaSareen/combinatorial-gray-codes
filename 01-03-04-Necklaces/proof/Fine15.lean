import Fine15P0
import Fine15P1
import Fine15P2
import Fine15P3
import Fine15P4
import Fine15P5
import Fine15P6
import Fine15P7
import Fine15P8
import Fine15P9
import Fine15P10
import Fine15P11
import Fine15P12
import Fine15P13
import Fine15P14
import Fine15P15
import Fine15P16
import Fine15P17
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nd : fresh 0 S = true := by decide +kernel
theorem mk : maskOK pos S m = true := maskOK_append mk0 (maskOK_append mk1 (maskOK_append mk2 (maskOK_append mk3 (maskOK_append mk4 (maskOK_append mk5 (maskOK_append mk6 (maskOK_append mk7 (maskOK_append mk8 (maskOK_append mk9 (maskOK_append mk10 (maskOK_append mk11 (maskOK_append mk12 (mk13)))))))))))))
theorem va : ∀ i, i < S.length → (validAt pos 3 S) i = true := by
  have h : Covers (validAt pos 3 S) 2174 [(2100, 74), (2000, 100), (1900, 100), (1800, 100), (1700, 100), (1600, 100), (1500, 100), (1400, 100), (1300, 100), (1200, 100), (1100, 100), (1000, 100), (900, 100), (800, 100), (700, 100), (600, 100), (500, 100), (400, 100), (300, 100), (200, 100), (100, 100), (0, 100)] :=
    ⟨rfl,va21,⟨rfl,va20,⟨rfl,va19,⟨rfl,va18,⟨rfl,va17,⟨rfl,va16,⟨rfl,va15,⟨rfl,va14,⟨rfl,va13,⟨rfl,va12,⟨rfl,va11,⟨rfl,va10,⟨rfl,va9,⟨rfl,va8,⟨rfl,va7,⟨rfl,va6,⟨rfl,va5,⟨rfl,va4,⟨rfl,va3,⟨rfl,va2,⟨rfl,va1,⟨rfl,va0,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have e : S.length = 2174 := by decide +kernel
  rw [e];exact covers_sound h
theorem ad : ∀ i, i < S.length - 1 → (stepAt pos S) i = true := by
  have h : Covers (stepAt pos S) 2173 [(2150, 23), (2100, 50), (2050, 50), (2000, 50), (1950, 50), (1900, 50), (1850, 50), (1800, 50), (1750, 50), (1700, 50), (1650, 50), (1600, 50), (1550, 50), (1500, 50), (1450, 50), (1400, 50), (1350, 50), (1300, 50), (1250, 50), (1200, 50), (1150, 50), (1100, 50), (1050, 50), (1000, 50), (950, 50), (900, 50), (850, 50), (800, 50), (750, 50), (700, 50), (650, 50), (600, 50), (550, 50), (500, 50), (450, 50), (400, 50), (350, 50), (300, 50), (250, 50), (200, 50), (150, 50), (100, 50), (50, 50), (0, 50)] :=
    ⟨rfl,ad43,⟨rfl,ad42,⟨rfl,ad41,⟨rfl,ad40,⟨rfl,ad39,⟨rfl,ad38,⟨rfl,ad37,⟨rfl,ad36,⟨rfl,ad35,⟨rfl,ad34,⟨rfl,ad33,⟨rfl,ad32,⟨rfl,ad31,⟨rfl,ad30,⟨rfl,ad29,⟨rfl,ad28,⟨rfl,ad27,⟨rfl,ad26,⟨rfl,ad25,⟨rfl,ad24,⟨rfl,ad23,⟨rfl,ad22,⟨rfl,ad21,⟨rfl,ad20,⟨rfl,ad19,⟨rfl,ad18,⟨rfl,ad17,⟨rfl,ad16,⟨rfl,ad15,⟨rfl,ad14,⟨rfl,ad13,⟨rfl,ad12,⟨rfl,ad11,⟨rfl,ad10,⟨rfl,ad9,⟨rfl,ad8,⟨rfl,ad7,⟨rfl,ad6,⟨rfl,ad5,⟨rfl,ad4,⟨rfl,ad3,⟨rfl,ad2,⟨rfl,ad1,⟨rfl,ad0,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have e : S.length - 1 = 2173 := by decide +kernel
  rw [e];exact covers_sound h
theorem cv : ∀ i, i < 2^15 → (coverAt 15 3 m) i = true := by
  have h : Covers (coverAt 15 3 m) 32768 [(31744, 1024), (30720, 1024), (29696, 1024), (28672, 1024), (27648, 1024), (26624, 1024), (25600, 1024), (24576, 1024), (23552, 1024), (22528, 1024), (21504, 1024), (20480, 1024), (19456, 1024), (18432, 1024), (17408, 1024), (16384, 1024), (15360, 1024), (14336, 1024), (13312, 1024), (12288, 1024), (11264, 1024), (10240, 1024), (9216, 1024), (8192, 1024), (7168, 1024), (6144, 1024), (5120, 1024), (4096, 1024), (3072, 1024), (2048, 1024), (1024, 1024), (0, 1024)] :=
    ⟨rfl,cv31,⟨rfl,cv30,⟨rfl,cv29,⟨rfl,cv28,⟨rfl,cv27,⟨rfl,cv26,⟨rfl,cv25,⟨rfl,cv24,⟨rfl,cv23,⟨rfl,cv22,⟨rfl,cv21,⟨rfl,cv20,⟨rfl,cv19,⟨rfl,cv18,⟨rfl,cv17,⟨rfl,cv16,⟨rfl,cv15,⟨rfl,cv14,⟨rfl,cv13,⟨rfl,cv12,⟨rfl,cv11,⟨rfl,cv10,⟨rfl,cv9,⟨rfl,cv8,⟨rfl,cv7,⟨rfl,cv6,⟨rfl,cv5,⟨rfl,cv4,⟨rfl,cv3,⟨rfl,cv2,⟨rfl,cv1,⟨rfl,cv0,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have e : 2^15 = 32768 := by decide +kernel
  rw [e];exact covers_sound h
theorem closes : fineEdge pos (S.getD (S.length-1) 0, S.getD 0 0) = true := by decide +kernel
/-- The band r = 3 at n = 15 has a one-bit Hamilton cycle in which no spaced word loses a one. -/
theorem cycle : Opus02.FineBand (n:=15) pos 3 := cert (by decide +kernel) nd va mk cv ad closes
end Fine15

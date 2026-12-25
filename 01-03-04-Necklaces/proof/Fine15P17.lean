import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem va3 : allRange (validAt pos 3 S) 300 100 = true := by decide +kernel
/- Divide the same range into two kernel reductions with bounded memory. -/
namespace va21
  theorem join {f : Nat → Bool} {a k l : Nat}
      (h : allRange f a k = true) (g : allRange f (a+k) l = true) :
      allRange f a (k+l) = true := by
    induction k generalizing a with
    | zero => simpa using g
    | succ k ih =>
      rw [allRange, Bool.and_eq_true] at h
      rw [Nat.succ_add, allRange, Bool.and_eq_true]
      exact ⟨h.1, ih h.2 (by rwa [show a+1+k=a+(k+1) by omega])⟩
  theorem left : allRange (validAt pos 3 S) 2100 37 = true := by decide +kernel
  theorem right : allRange (validAt pos 3 S) 2137 37 = true := by decide +kernel
end va21
theorem va21 : allRange (validAt pos 3 S) 2100 74 = true :=
  va21.join (a:=2100) (k:=37) (l:=37) va21.left va21.right
theorem ad17 : allRange (stepAt pos S) 850 50 = true := by decide +kernel
theorem ad35 : allRange (stepAt pos S) 1750 50 = true := by decide +kernel
theorem cv9 : allRange (coverAt 15 3 m) 9216 1024 = true := by decide +kernel
theorem cv27 : allRange (coverAt 15 3 m) 27648 1024 = true := by decide +kernel
end Fine15

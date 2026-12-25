import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem va1 : allRange (validAt pos 3 S) 100 100 = true := by decide +kernel
/- Divide the same range into two kernel reductions with bounded memory. -/
namespace va19
  theorem join {f : Nat → Bool} {a k l : Nat}
      (h : allRange f a k = true) (g : allRange f (a+k) l = true) :
      allRange f a (k+l) = true := by
    induction k generalizing a with
    | zero => simpa using g
    | succ k ih =>
      rw [allRange, Bool.and_eq_true] at h
      rw [Nat.succ_add, allRange, Bool.and_eq_true]
      exact ⟨h.1, ih h.2 (by rwa [show a+1+k=a+(k+1) by omega])⟩
  theorem left : allRange (validAt pos 3 S) 1900 50 = true := by decide +kernel
  theorem right : allRange (validAt pos 3 S) 1950 50 = true := by decide +kernel
end va19
theorem va19 : allRange (validAt pos 3 S) 1900 100 = true :=
  va19.join (a:=1900) (k:=50) (l:=50) va19.left va19.right
theorem ad15 : allRange (stepAt pos S) 750 50 = true := by decide +kernel
theorem ad33 : allRange (stepAt pos S) 1650 50 = true := by decide +kernel
theorem cv7 : allRange (coverAt 15 3 m) 7168 1024 = true := by decide +kernel
theorem cv25 : allRange (coverAt 15 3 m) 25600 1024 = true := by decide +kernel
end Fine15

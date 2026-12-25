import Fine15Data
/-! Written by gencert.py: part of the kernel check of a cycle of the band r = 3 at length 15. -/
namespace Fine15
open DD Check Chunk FineCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem va2 : allRange (validAt pos 3 S) 200 100 = true := by decide +kernel
/- Divide the same range into two kernel reductions with bounded memory. -/
namespace va20
  theorem join {f : Nat → Bool} {a k l : Nat}
      (h : allRange f a k = true) (g : allRange f (a+k) l = true) :
      allRange f a (k+l) = true := by
    induction k generalizing a with
    | zero => simpa using g
    | succ k ih =>
      rw [allRange, Bool.and_eq_true] at h
      rw [Nat.succ_add, allRange, Bool.and_eq_true]
      exact ⟨h.1, ih h.2 (by rwa [show a+1+k=a+(k+1) by omega])⟩
  theorem left : allRange (validAt pos 3 S) 2000 50 = true := by decide +kernel
  theorem right : allRange (validAt pos 3 S) 2050 50 = true := by decide +kernel
end va20
theorem va20 : allRange (validAt pos 3 S) 2000 100 = true :=
  va20.join (a:=2000) (k:=50) (l:=50) va20.left va20.right
theorem ad16 : allRange (stepAt pos S) 800 50 = true := by decide +kernel
theorem ad34 : allRange (stepAt pos S) 1700 50 = true := by decide +kernel
theorem cv8 : allRange (coverAt 15 3 m) 8192 1024 = true := by decide +kernel
theorem cv26 : allRange (coverAt 15 3 m) 26624 1024 = true := by decide +kernel
end Fine15

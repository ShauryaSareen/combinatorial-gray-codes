import Star
namespace Star
open StarLift
variable {m : Nat} [NeZero m]
def identityBoard (m : Nat) : Board m := ⟨id,fun _ _ e => e,fun b => ⟨b,rfl⟩⟩
def untwisted (m : Nat) [NeZero m] : Twist m where
  lab _ := identityBoard m
  step _ _ := rfl
  markers := ⟨none,some 0,by simp,fun _ => ⟨rfl,rfl⟩⟩

def exchange (a b s : Slot m) := if s = a then b else if s = b then a else s
omit [NeZero m] in
theorem twice (a b s : Slot m) : exchange a b (exchange a b s) = s := by
  by_cases h : s = a
  · subst s; by_cases e : a = b <;> simp [exchange,e,Ne.symm]
  by_cases k : s = b
  · subst s; simp [exchange,h]
  simp [exchange,h,k]
def transposition (a b : Slot m) : Board m where
  atPos := exchange a b
  inj x y h := by
    have e := congrArg (exchange a b) h
    simpa only [twice] using e
  onto x := ⟨exchange a b x,twice a b x⟩
def parityLab (a b : Slot m) (j : Fin m) : Board m :=
  if j.val % 2 = 0 then identityBoard m else transposition a b
theorem nextOdd (even : m % 2 = 0) (j : Fin m) :
    (next j).val % 2 = 0 ↔ j.val % 2 ≠ 0 := by
  unfold next
  split
  · change (j.val + 1) % 2 = 0 ↔ j.val % 2 ≠ 0
    omega
  · change 0 % 2 = 0 ↔ j.val % 2 ≠ 0
    omega
def corrected (even : m % 2 = 0) (a b N M : Slot m)
    (ne : N ≠ M) (na : N ≠ a) (nb : N ≠ b) (ma : M ≠ a) (mb : M ≠ b) : Twist m where
  lab := parityLab a b
  step j s := by
    have z : (next (0 : Fin m)).val % 2 ≠ 0 := by rw [Ne, nextOdd even]; simp
    by_cases h : j.val % 2 = 0
    · simp [parityLab,z,h,nextOdd even,identityBoard]
    · simp [parityLab,z,h,nextOdd even,identityBoard,transposition,twice]
  markers := by
    refine ⟨N,M,ne,?_⟩
    intro j
    unfold parityLab
    split <;> simp [identityBoard,transposition,exchange,na,nb,ma,mb]
#print axioms corrected
end Star

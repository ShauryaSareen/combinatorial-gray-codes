import Star
namespace Star
open StarLift
variable {m : Nat}

-- Pick the slot of N unless it is central, in which case pick M.
def Marked (N M : Slot m) (x : Board m) (i : Fin m) : Prop :=
  x.atPos (some i) = N ∨ (x.atPos none = N ∧ x.atPos (some i) = M)

theorem existsMark (N M : Slot m) (ne : N ≠ M) (x : Board m) :
    ∃ i, Marked N M x i := by
  obtain ⟨a,ha⟩ := x.onto N
  cases a with
  | some i => exact ⟨i,Or.inl ha⟩
  | none =>
    obtain ⟨b,hb⟩ := x.onto M
    cases b with
    | none => exact False.elim (ne (ha.symm.trans hb))
    | some i => exact ⟨i,Or.inr ⟨ha,hb⟩⟩

theorem uniqueMark (N M : Slot m) (x : Board m) (i j : Fin m)
    (hi : Marked N M x i) (hj : Marked N M x j) : i = j := by
  rcases hi with hi | ⟨h,hi⟩ <;> rcases hj with hj | ⟨g,hj⟩
  · exact Option.some.inj (x.inj _ _ (hi.trans hj.symm))
  · cases x.inj _ _ (hi.trans g.symm)
  · cases x.inj _ _ (hj.trans h.symm)
  · exact Option.some.inj (x.inj _ _ (hi.trans hj.symm))

variable [NeZero m] (T : Twist m) (N M : Slot m)
theorem translateMark (fix : ∀ j, (T.lab j).atPos N = N ∧ (T.lab j).atPos M = M)
    (x : Board m) (i j : Fin m) (hi : Marked N M x i) :
    Marked N M (act T j x) (rot j i) := by
  change (act T j x).atPos (push j (some i)) = N ∨
    ((act T j x).atPos (push j none) = N ∧ (act T j x).atPos (push j (some i)) = M)
  rw [evalPush,evalPush]
  rcases hi with h | ⟨h,g⟩
  · exact Or.inl (by rw [h,(fix j).1])
  · exact Or.inr (by rw [h,g,(fix j).1,(fix j).2]; exact ⟨rfl,rfl⟩)

theorem normalize (ne : N ≠ M)
    (fix : ∀ j, (T.lab j).atPos N = N ∧ (T.lab j).atPos M = M) (x : Board m) :
    ∃ j, Marked N M (act T j x) 0 ∧ ∀ l, Marked N M (act T l x) 0 → l = j := by
  obtain ⟨i,hi⟩ := existsMark N M ne x
  obtain ⟨j,hj,u⟩ := full i 0
  exact ⟨j,hj ▸ translateMark T N M fix x i j hi,fun l h =>
    u l (uniqueMark N M _ _ _ (translateMark T N M fix x i l hi) h)⟩
#print axioms normalize

theorem actInj (j : Fin m) (x y : Board m) (h : act T j x = act T j y) : x = y := by
  have e : x.atPos = y.atPos := by
    funext a
    apply (T.lab j).inj
    rw [← evalPush,← evalPush,h]
  cases x; cases y; congr
theorem transversal (fix : ∀ j, (T.lab j).atPos N = N ∧ (T.lab j).atPos M = M)
    (x y : Board m) (hx : Marked N M x 0) (hy : Marked N M y 0)
    (j l : Fin m) (e : act T j x = act T l y) : j = l ∧ x = y := by
  have h := translateMark T N M fix x 0 j hx
  rw [e] at h
  have eq := uniqueMark N M _ _ _ h (translateMark T N M fix y 0 l hy)
  obtain ⟨_,_,uniq⟩ := full 0 (rot l 0)
  have jl := (uniq j eq).trans (uniq l rfl).symm
  subst l
  exact ⟨rfl,actInj T j x y e⟩
#print axioms transversal
end Star

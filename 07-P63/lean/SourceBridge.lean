import Assembly
import Three

/-! The declarations of the original checkpoint, read in the shared definitions.
`Star.Twist` is exactly a letter permutation `t` with `t^m = 1` and two fixed letters,
`Star.act` is the iterated twist, and `Star.starLift` gives a balanced shifted cycle. -/
namespace P63
open Star StarLift
variable {m d : Nat} [NeZero m]

theorem next_eq_succ (j : Fin m) : next j = succ j := by
  have hj := j.isLt
  apply Fin.ext
  unfold next succ
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · show 0 = (j.val + 1) % m
    have e : j.val + 1 = m := by omega
    rw [e, Nat.mod_self]

theorem Twist.lab_zero (T : Twist m) : T.lab 0 = one m := by
  apply Board.ext
  intro a
  obtain ⟨b, rfl⟩ := (T.lab (next 0)).onto a
  exact T.step 0 b

theorem Twist.lab_eq (T : Twist m) (j : Nat) (hj : j < m) :
    T.lab ⟨j, hj⟩ = pow (T.lab (next 0)) j := by
  induction j with
  | zero => exact Twist.lab_zero T
  | succ j ih =>
    rw [pow_succ', ← ih (by omega)]
    apply Board.ext
    intro a
    have := T.step ⟨j, by omega⟩ a
    rw [mul_apply, this]
    congr 2
    unfold next
    rw [dif_pos hj]

/-- A `Star.Twist` is an admissible letter permutation. -/
theorem Twist.admissible (T : Twist m) : Admissible (T.lab (next 0)) := by
  obtain ⟨a, b, ne, h⟩ := T.markers
  refine ⟨⟨a, b, ne, (h _).1, (h _).2⟩, ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have e := Twist.lab_eq T (m - 1) (by omega)
  have : pow (T.lab (next 0)) (m - 1 + 1) = one m := by
    rw [pow_succ', ← e, ← Twist.lab_zero T]
    apply Board.ext
    intro a
    rw [mul_apply, T.step]
    congr 2
    unfold next
    rw [dif_neg (by show ¬ m - 1 + 1 < m; omega)]
  rwa [show m - 1 + 1 = m by omega] at this

/-- Conversely every admissible letter permutation gives a `Star.Twist`. -/
theorem exists_twist {t : Board m} (h : Admissible t) (hm : 2 ≤ m) :
    ∃ T : Twist m, T.lab (next 0) = t := by
  obtain ⟨⟨a, b, ne, ha, hb⟩, ht⟩ := h
  have nv : (next (0 : Fin m)).val = 1 := by
    unfold next; rw [dif_pos (by show 0 + 1 < m; omega)]; rfl
  refine ⟨⟨fun j => pow t j.val, fun j s => ?_, a, b, ne, fun j => ⟨pow_fix ha _, pow_fix hb _⟩⟩, ?_⟩
  · show (mul (pow t j.val) (pow t (next (0 : Fin m)).val)).atPos s = (pow t (next j).val).atPos s
    rw [nv]
    congr 1
    show mul (pow t j.val) (mul t (one m)) = _
    rw [mul_one, ← pow_succ', next_eq_succ]
    have hj := j.isLt
    by_cases c : j.val + 1 = m
    · rw [c, ht, succ]; simp only [c, Nat.mod_self]; rfl
    · rw [succ]; simp only [Nat.mod_eq_of_lt (show j.val + 1 < m by omega)]
  · show pow t (next (0 : Fin m)).val = t
    rw [nv]; rfl

omit [NeZero m] in
theorem rot_eq (j i : Fin m) : rot j i = plus i j.val := by
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  rw [plus_val, Nat.mod_eq_of_lt hj]
  unfold rot
  split <;> rfl

theorem act_eq_iter (T : Twist m) (j : Fin m) (x : Board m) :
    act T j x = iter (twist (T.lab (next 0))) j.val x := by
  rw [iter_twist, ← Twist.lab_eq T j.val j.isLt]
  apply Board.ext
  intro a
  obtain ⟨b, rfl⟩ := pfull j a
  rw [evalPush]
  have : push j b = (pow (turn m) j.val).atPos b := by
    cases b with
    | none => exact (pow_turn_none _).symm
    | some i => rw [pow_turn_some, ← rot_eq]; rfl
  rw [this, move_apply]

/-- `Star.starLift` in the shared definitions, with the same three hypotheses. -/
theorem starLift_balanced [NeZero d] (T : Twist m) (p : Fin d → Board m) (c : Fin d → Fin m)
    (long : 3 ≤ m * d)
    (cover : ∀ v, ∃ i j, act T j (p i) = v)
    (different : ∀ i k j l, act T j (p i) = act T l (p k) → i = k)
    (path : ∀ i, Edge (p i) (if i.val+1<d then p (next i)
          else act T (next 0) (p 0)) (c i)) :
    ∃ v : Fin (m * d) → Board m, IsBalanced v ∧ ShiftInvariant v (twist (T.lab (next 0))) := by
  have h := flat_hamCycle (starLift T p c cover different path) long
  have s : ShiftInvariant (flat fun z : Fin m × Fin d => act T z.1 (p z.2))
      (twist (T.lab (next 0))) := by
    apply flat_shift
    intro j i
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hj := j.isLt
    simp only [act_eq_iter, next_eq_succ j]
    by_cases c : j.val + 1 = m
    · have o := (Twist.admissible T).hasOrder hm
      have e : (succ j).val = 0 := by simp [succ, c]
      rw [e]
      have := o.2.1 (p i)
      have q : iter (twist (T.lab (next 0))) (j.val + 1) (p i) = p i :=
        (congrArg (fun k => iter (twist (T.lab (next 0))) k (p i)) c).trans this
      exact q
    · have e : (succ j).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [e]; rfl
  exact ⟨_, balanced_of_twist (Nat.pos_of_ne_zero (NeZero.ne m)) (Twist.admissible T) h s, s⟩

/-- The existing direct proof for three letters, in the shared definitions. -/
theorem three_hamCycle : IsHamCycle (flat Three.walk) := flat_hamCycle Three.cycle (by decide)

end P63

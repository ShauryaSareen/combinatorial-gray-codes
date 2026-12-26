import Interface

/-! Group laws for boards, edges as right multiplication, and symmetries. -/
namespace P63
open Star
variable {m L : Nat}

@[simp] theorem one_apply (a : Slot m) : (one m).atPos a = a := rfl
@[simp] theorem mul_apply (x y : Board m) (a : Slot m) :
    (mul x y).atPos a = x.atPos (y.atPos a) := rfl
@[simp] theorem apply_inv (x : Board m) (a : Slot m) : x.atPos ((inv x).atPos a) = a :=
  Classical.choose_spec (x.onto a)
@[simp] theorem inv_apply (x : Board m) (a : Slot m) : (inv x).atPos (x.atPos a) = a :=
  x.inj _ _ (apply_inv x _)

theorem mul_assoc (x y z : Board m) : mul (mul x y) z = mul x (mul y z) := rfl
@[simp] theorem one_mul (x : Board m) : mul (one m) x = x := rfl
@[simp] theorem mul_one (x : Board m) : mul x (one m) = x := rfl
@[simp] theorem mul_inv (x : Board m) : mul x (inv x) = one m := Board.ext (by simp)
@[simp] theorem inv_mul (x : Board m) : mul (inv x) x = one m := Board.ext (by simp)
@[simp] theorem inv_mul_cancel (x y : Board m) : mul (inv x) (mul x y) = y := Board.ext (by simp)
@[simp] theorem mul_inv_cancel (x y : Board m) : mul x (mul (inv x) y) = y := Board.ext (by simp)
theorem mul_left_cancel {x y z : Board m} (h : mul x y = mul x z) : y = z := by
  rw [← inv_mul_cancel x y, h, inv_mul_cancel]
theorem mul_right_cancel {x y z : Board m} (h : mul y x = mul z x) : y = z := by
  have := congrArg (fun w => mul w (inv x)) h
  simpa only [mul_assoc, mul_inv, mul_one] using this
theorem inv_eq {x y : Board m} (h : mul x y = one m) : inv x = y :=
  mul_left_cancel (x := x) (by rw [h, mul_inv])
@[simp] theorem inv_inv (x : Board m) : inv (inv x) = x := inv_eq (inv_mul x)
@[simp] theorem inv_one : inv (one m) = one m := inv_eq rfl
theorem inv_mul_rev (x y : Board m) : inv (mul x y) = mul (inv y) (inv x) :=
  inv_eq (Board.ext (by simp))

theorem pow_succ (t : Board m) (k : Nat) : pow t (k+1) = mul t (pow t k) := rfl
theorem pow_add (t : Board m) (j k : Nat) : pow t (j + k) = mul (pow t j) (pow t k) := by
  induction j with
  | zero => simp [pow]
  | succ j ih => rw [Nat.succ_add, pow_succ, ih, pow_succ, mul_assoc]
theorem pow_succ' (t : Board m) (k : Nat) : pow t (k+1) = mul (pow t k) t := by
  rw [pow_add]; rfl
theorem pow_mul (t : Board m) (j k : Nat) : pow t (j * k) = pow (pow t j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, pow_add, ih, pow_succ']
theorem one_pow (k : Nat) : pow (one m) k = one m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih]; rfl
theorem pow_fix {t : Board m} {a : Slot m} (h : t.atPos a = a) (k : Nat) :
    (pow t k).atPos a = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, mul_apply, ih, h]
theorem inv_pow_comm (t : Board m) (k : Nat) : inv (pow t k) = pow (inv t) k := by
  induction k with
  | zero => simp [pow]
  | succ k ih => rw [pow_succ, inv_mul_rev, ih, pow_succ']

/-! ### Edges -/

@[simp] theorem swap_swap (i : Fin m) (a : Slot m) : swap i (swap i a) = a := by
  cases a with
  | none => simp [swap]
  | some k => by_cases h : k = i <;> simp [swap, h]
@[simp] theorem swap_none (i : Fin m) : swap i none = some i := rfl
@[simp] theorem swap_self (i : Fin m) : swap i (some i) = none := by simp [swap]
theorem swap_other {i k : Fin m} (h : k ≠ i) : swap i (some k) = some k := by simp [swap, h]

/-- The star transposition of the center with leaf `i`, as a board. -/
def tau (i : Fin m) : Board m :=
  ⟨swap i, fun a b h => by simpa using congrArg (swap i) h, fun b => ⟨swap i b, by simp⟩⟩
@[simp] theorem tau_apply (i : Fin m) (a : Slot m) : (tau i).atPos a = swap i a := rfl
@[simp] theorem tau_tau (i : Fin m) : mul (tau i) (tau i) = one m := Board.ext (by simp)

theorem edge_iff {x y : Board m} {i : Fin m} : Edge x y i ↔ y = mul x (tau i) := by
  constructor
  · intro h
    apply Board.ext
    intro a
    have := h (swap i a)
    simpa using this
  · rintro rfl a
    simp
theorem Edge.symm {x y : Board m} {i : Fin m} (h : Edge x y i) : Edge y x i := by
  intro a
  have := h (swap i a)
  simpa using this.symm
theorem Adj.symm {x y : Board m} (h : Adj x y) : Adj y x := h.imp fun _ => Edge.symm
/-- The color of an edge is determined by its ends. -/
theorem Edge.unique {x y : Board m} {i j : Fin m} (h : Edge x y i) (k : Edge x y j) : i = j := by
  have e := (h none).trans (k none).symm
  exact Option.some.inj (y.inj _ _ e)
theorem Edge.ne {x y : Board m} {i : Fin m} (h : Edge x y i) : x ≠ y := by
  rintro rfl
  cases x.inj _ _ (h none)
theorem Adj.ne {x y : Board m} (h : Adj x y) : x ≠ y := h.elim fun _ => Edge.ne

/-! ### Symmetries -/

@[simp] theorem move_apply (p t x : Board m) (a : Slot m) :
    (move p t x).atPos (p.atPos a) = t.atPos (x.atPos a) := by simp [move]

theorem move_inj {p t x y : Board m} (h : move p t x = move p t y) : x = y := by
  apply Board.ext
  intro a
  apply t.inj
  rw [← move_apply p t x, h, move_apply]

theorem move_onto (p t y : Board m) : ∃ x, move p t x = y :=
  ⟨mul (inv t) (mul y p), Board.ext (by simp [move])⟩

theorem move_mul (p q s t x : Board m) :
    move p s (move q t x) = move (mul p q) (mul s t) x := by
  simp [move, inv_mul_rev, mul_assoc]

@[simp] theorem move_one (x : Board m) : move (one m) (one m) x = x := by simp [move]

theorem iter_move (p t : Board m) (k : Nat) (x : Board m) :
    iter (move p t) k x = move (pow p k) (pow t k) x := by
  induction k with
  | zero => simp [iter, pow]
  | succ k ih => rw [iter, ih, move_mul]; rfl

/-- A leaf permutation and a letter permutation send an edge of color `i` to one of color `p i`. -/
theorem move_edge {p t x y : Board m} {i j : Fin m} (h0 : p.atPos none = none)
    (hi : p.atPos (some i) = some j) (h : Edge x y i) : Edge (move p t x) (move p t y) j := by
  intro b
  obtain ⟨a, rfl⟩ := p.onto b
  have e : swap j (p.atPos a) = p.atPos (swap i a) := by
    cases a with
    | none => simp [h0, hi]
    | some k =>
      by_cases c : k = i
      · subst c; simp [h0, hi]
      · rw [swap_other c]
        cases g : p.atPos (some k) with
        | none => exact absurd (p.inj _ _ (g.trans h0.symm)) (by simp)
        | some l =>
          refine swap_other fun q => c ?_
          subst q
          exact Option.some.inj (p.inj _ _ (g.trans hi.symm))
  rw [e, move_apply, move_apply, h]

@[simp] theorem turn_none : (turn m).atPos none = none := rfl
@[simp] theorem turn_some (i : Fin m) : (turn m).atPos (some i) = some (succ i) := rfl

theorem pow_turn_none (k : Nat) : (pow (turn m) k).atPos none = none := pow_fix turn_none k

theorem pow_turn_some (k : Nat) (i : Fin m) :
    (pow (turn m) k).atPos (some i) = some (plus i k) := by
  induction k with
  | zero => simp [pow, plus, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ, mul_apply, ih, turn_some]
    simp only [succ, plus, Option.some.injEq, Fin.mk.injEq]
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem pow_turn : pow (turn m) m = one m := by
  apply Board.ext
  intro a
  cases a with
  | none => exact pow_turn_none m
  | some i => rw [pow_turn_some]; simp [plus, Nat.mod_eq_of_lt i.isLt]

theorem turn_transitive (a b : Fin m) : ∃ j, (pow (turn m) j).atPos (some a) = some b := by
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨m - a.val + b.val, ?_⟩
  rw [pow_turn_some, Option.some.injEq]
  apply Fin.ext
  show (a.val + (m - a.val + b.val)) % m = b.val
  rw [show a.val + (m - a.val + b.val) = m + b.val by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt hb]

theorem twist_edge {t x y : Board m} {i : Fin m} (h : Edge x y i) :
    Edge (twist t x) (twist t y) (succ i) := move_edge turn_none (turn_some i) h

theorem iter_twist (t x : Board m) (k : Nat) :
    iter (twist t) k x = move (pow (turn m) k) (pow t k) x := iter_move _ _ _ _

/-- With two fixed letters, the first `m` powers of the twist move every vertex. -/
theorem twist_free {t : Board m} {M N : Slot m} (ne : M ≠ N) (hM : t.atPos M = M)
    (hN : t.atPos N = N) (x : Board m) {j : Nat} (h0 : 0 < j) (hj : j < m) :
    iter (twist t) j x ≠ x := by
  rw [iter_twist]
  intro h
  have key : ∀ (P : Slot m) (i : Fin m), t.atPos P = P → x.atPos (some i) = P → False := by
    intro P i hP hx
    have e := move_apply (pow (turn m) j) (pow t j) x (some i)
    rw [h, hx, pow_fix hP, ← hx, pow_turn_some] at e
    have e := congrArg Fin.val (Option.some.inj (x.inj _ _ e))
    have hi := i.isLt
    simp only [plus] at e
    by_cases c : i.val + j < m
    · rw [Nat.mod_eq_of_lt c] at e; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  obtain ⟨u, hu⟩ := x.onto M
  obtain ⟨v, hv⟩ := x.onto N
  cases u with
  | some i => exact key M i hM hu
  | none =>
    cases v with
    | some i => exact key N i hN hv
    | none => exact ne (hu.symm.trans hv)

theorem Admissible.hasOrder {t : Board m} (hm : 0 < m) (h : Admissible t) :
    HasOrder (twist t) m := by
  obtain ⟨⟨M, N, ne, hM, hN⟩, ht⟩ := h
  refine ⟨hm, fun x => ?_, fun j h0 hj => ⟨one m, twist_free ne hM hN _ h0 hj⟩⟩
  rw [iter_twist, pow_turn, ht, move_one]

/-- A cycle shifted by the twist has the color-transitive symmetry of order `m`. -/
theorem Admissible.colorTransitive {t : Board m} (hm : 0 < m) (h : Admissible t)
    {v : Fin L → Board m} (hv : ShiftInvariant v (twist t)) : ColorTransitive v :=
  ⟨turn m, t, turn_none, turn_transitive, h.hasOrder hm, hv⟩

/-- A shift preserves the edge set. -/
theorem ShiftInvariant.edgeInvariant {v : Fin L → Board m} {F : Board m → Board m}
    (h : ShiftInvariant v F) : EdgeInvariant v F := by
  obtain ⟨s, hs⟩ := h
  refine fun i => ⟨plus i s, Or.inl ⟨hs i, ?_⟩⟩
  rw [hs]
  congr 1
  simp only [succ, plus, Fin.mk.injEq, Nat.mod_add_mod]
  congr 1; omega

end P63

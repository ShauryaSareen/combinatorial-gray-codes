import QuotientDefs
namespace P63.Q
open Star
variable {k : Nat}

/-! ### Iteration -/
theorem iter_add {α : Type} (F : α → α) (a b : Nat) (x : α) :
    iter F (a+b) x = iter F a (iter F b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; simp only [iter, ih]
theorem iter_mod {α : Type} (F : α → α) (m : Nat) (h : ∀ x, iter F m x = x) (a : Nat) (x : α) :
    iter F (a % m) x = iter F a x := by
  have h2 (q : Nat) : ∀ x, iter F (m*q) x = x := by
    induction q with
    | zero => intro x; rfl
    | succ q ih => intro x; rw [Nat.mul_succ, iter_add, h, ih]
  conv => rhs; rw [← Nat.mod_add_div a m, iter_add, h2]
theorem iter_map {α β : Type} (F : α → α) (G : β → β) (f : α → β) (h : ∀ x, G (f x) = f (F x))
    (a : Nat) (x : α) : iter G a (f x) = f (iter F a x) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [iter, ih, h]

/-- integer power of a map of order dividing m -/
def izt {α : Type} (F : α → α) (m : Nat) (z : Int) (x : α) : α := iter F (z % (m:Int)).toNat x

theorem izt_nat {α : Type} {F : α → α} {m : Nat} (h : ∀ x, iter F m x = x) (a : Nat) (x : α) :
    izt F m a x = iter F a x := by
  unfold izt; rw [← Int.natCast_emod, Int.toNat_natCast, iter_mod F m h]
theorem izt_congr {α : Type} {F : α → α} {m : Nat} {a b : Int} (h : a % m = b % m) (x : α) :
    izt F m a x = izt F m b x := by unfold izt; rw [h]
theorem izt_add {α : Type} {F : α → α} {m : Nat} (hm : 0 < m) (h : ∀ x, iter F m x = x)
    (a b : Int) (x : α) : izt F m a (izt F m b x) = izt F m (a+b) x := by
  have e (z : Int) : ∃ n : Nat, z % m = (n : Int) % m :=
    ⟨(z % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]⟩
  obtain ⟨p, hp⟩ := e a
  obtain ⟨q, hq⟩ := e b
  rw [izt_congr hp, izt_congr hq, izt_nat h, izt_nat h, ← iter_add, ← izt_nat h]
  apply izt_congr
  rw [Int.natCast_add, Int.add_emod, ← hp, ← hq, ← Int.add_emod]

/-! ### The one-step map -/
variable {m : Nat}
theorem inv_right (x : Board m) (b : Slot m) : x.atPos ((inv x).atPos b) = b :=
  Classical.choose_spec (x.onto b)
theorem inv_left (x : Board m) (a : Slot m) : (inv x).atPos (x.atPos a) = a :=
  x.inj _ _ (inv_right x _)
theorem twist_turn (t x : Board m) (a : Slot m) :
    (twist t x).atPos ((turn m).atPos a) = t.atPos (x.atPos a) := by
  simp [twist, move, mul, inv_left]
theorem twist_none (t x : Board m) : (twist t x).atPos none = t.atPos (x.atPos none) :=
  twist_turn t x none
theorem twist_some (t x : Board m) (i : Fin m) :
    (twist t x).atPos (some (succ i)) = t.atPos (x.atPos (some i)) := twist_turn t x (some i)

theorem swap_turn (i : Fin m) (a : Slot m) :
    swap (succ i) ((turn m).atPos a) = (turn m).atPos (swap i a) := by
  cases a with
  | none => rfl
  | some j =>
    by_cases h : j = i
    · subst h; simp [swap, turn]
    · have : succ j ≠ succ i := fun e => h (Option.some.inj ((turn m).inj (some j) (some i) (congrArg some e)))
      simp [swap, turn, h, this]

theorem twist_edge (t x y : Board m) (i : Fin m) (h : Edge x y i) :
    Edge (twist t x) (twist t y) (succ i) := by
  intro a
  obtain ⟨b, rfl⟩ := (turn m).onto a
  rw [swap_turn, twist_turn, twist_turn, h]

theorem iter_edge (t : Board m) (n : Nat) (x y : Board m) (i : Fin m) (h : Edge x y i) :
    Edge (iter (twist t) n x) (iter (twist t) n y) (iter succ n i) := by
  induction n with
  | zero => exact h
  | succ n ih => exact twist_edge t _ _ _ ih

theorem iter_succ_val (n : Nat) (i : Fin m) : (iter succ n i).val = (i.val + n) % m := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ n ih => simp only [iter, succ, ih, Nat.mod_add_mod]; rfl

theorem iter_twist_none (t x : Board m) (n : Nat) :
    (iter (twist t) n x).atPos none = (pow t n).atPos (x.atPos none) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, twist_none, ih, pow, mul]
theorem iter_twist_some (t x : Board m) (n : Nat) (i : Fin m) :
    (iter (twist t) n x).atPos (some (iter succ n i)) = (pow t n).atPos (x.atPos (some i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, twist_some, ih, pow, mul]

theorem pow_fix (t : Board m) (a : Slot m) (h : t.atPos a = a) (n : Nat) : (pow t n).atPos a = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, mul, ih, h]

/-- The combined action has order dividing m. -/
theorem twist_order (t : Board m) (h : pow t m = one m) (x : Board m) :
    iter (twist t) m x = x := by
  apply Board.ext
  intro a
  cases a with
  | none => rw [iter_twist_none, h]; rfl
  | some i =>
    have e : iter succ m i = i := by
      apply Fin.ext; rw [iter_succ_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    conv => lhs; rw [← e]
    rw [iter_twist_some, h]; rfl

/-- Freeness: a power with a fixed point is trivial. -/
theorem twist_free (t : Board m) (h : ∃ M N, M ≠ N ∧ t.atPos M = M ∧ t.atPos N = N)
    (x : Board m) (n : Nat) (e : iter (twist t) n x = x) : n % m = 0 := by
  obtain ⟨M, N, ne, hM, hN⟩ := h
  have key (i : Fin m) (f : t.atPos (x.atPos (some i)) = x.atPos (some i)) : n % m = 0 := by
    have a := iter_twist_some t x n i
    rw [pow_fix t _ f, e] at a
    have b := Option.some.inj (x.inj _ _ a)
    have c := congrArg Fin.val b
    rw [iter_succ_val] at c
    have := i.isLt
    have d := Nat.div_add_mod (i.val + n) m
    have e2 : n = m * ((i.val + n) / m) := by omega
    rw [e2]; exact Nat.mul_mod_right _ _
  obtain ⟨a, ha⟩ := x.onto M
  obtain ⟨b, hb⟩ := x.onto N
  cases a with
  | some i => exact key i (by rw [ha, hM])
  | none =>
    cases b with
    | some i => exact key i (by rw [hb, hN])
    | none => exact absurd (ha.symm.trans hb) ne
end P63.Q

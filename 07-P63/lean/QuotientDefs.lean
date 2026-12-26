import Interface
/-!
P63, Section 2: definitions of the quotient, for an arbitrary admissible relabeling.
n = k+2 letters, m = k+1 leaves (indexed by Fin (k+1)), centre = `none`.
Big letters  Slot (k+1): N = none, M = some 0, letter i+1 of the paper = some i.succ.
Small letters Slot k: M = none, letter i+1 of the paper = some i.
Small slots   Slot k: centre * = none, slot i+1 of the paper = some i.
-/
namespace P63.Q
open Star
variable {k : Nat}

/-- The m = k+1 slots of a small board in cyclic order: *, 1, ..., k. -/
def toFin : Slot k → Fin (k+1)
| none => 0
| some i => i.succ
def ofFin (i : Fin (k+1)) : Slot k :=
  if h : i.val = 0 then none else some ⟨i.val-1, by omega⟩

@[simp] theorem ofFin_toFin (s : Slot k) : ofFin (toFin s) = s := by
  cases s <;> simp [ofFin, toFin]
@[simp] theorem toFin_ofFin (i : Fin (k+1)) : toFin (ofFin i) = i := by
  unfold ofFin; split
  · apply Fin.ext; simp [toFin, *]
  · apply Fin.ext; simp [toFin]; omega
theorem toFin_inj {a b : Slot k} (h : toFin a = toFin b) : a = b := by
  rw [← ofFin_toFin a, h, ofFin_toFin]

/-- predecessor in Z/(k+1); `succ` is the successor -/
def prv (i : Fin (k+1)) : Fin (k+1) := if i.val = 0 then ⟨k, by omega⟩ else ⟨i.val-1, by omega⟩
theorem succ_val (i : Fin (k+1)) : (succ i).val = if i.val = k then 0 else i.val+1 := by
  have := i.isLt
  simp only [succ]; split
  · simp [*]
  · exact Nat.mod_eq_of_lt (by omega)
theorem prv_val (i : Fin (k+1)) : (prv i).val = if i.val = 0 then k else i.val-1 := by
  unfold prv; split <;> rfl
theorem prv_succ (i : Fin (k+1)) : prv (succ i) = i := by
  have := i.isLt
  apply Fin.ext; rw [prv_val, succ_val]; split <;> split <;> omega
theorem succ_prv (i : Fin (k+1)) : succ (prv i) = i := by
  have := i.isLt
  apply Fin.ext; rw [succ_val, prv_val]; split <;> split <;> omega

/-- The cyclic shift of the k+1 small slots, *→1→2→...→k→*, and its inverse. -/
def cyc (k : Nat) : Board k where
  atPos s := ofFin (succ (toFin s))
  inj a b h := by
    have := congrArg toFin h
    rw [toFin_ofFin, toFin_ofFin] at this
    have := congrArg prv this
    rw [prv_succ, prv_succ] at this; exact toFin_inj this
  onto b := ⟨ofFin (prv (toFin b)), by simp [succ_prv]⟩
def cycInv (k : Nat) : Board k where
  atPos s := ofFin (prv (toFin s))
  inj a b h := by
    have := congrArg toFin h
    rw [toFin_ofFin, toFin_ofFin] at this
    have := congrArg succ this
    rw [succ_prv, succ_prv] at this; exact toFin_inj this
  onto b := ⟨ofFin (succ (toFin b)), by simp [prv_succ]⟩

/-- Admissible relabeling restricted to the small letters: fixes M, order divides k+1. -/
structure Small (t : Board k) : Prop where
  fix : t.atPos none = none
  order : pow t (k+1) = one k

/-- g of the paper: shift all k+1 slots forward one place and relabel by t:
`(g t a) (cyc s) = t (a s)`. -/
def g (t a : Board k) : Board k := mul t (mul a (cycInv k))

theorem g_cyc (t a : Board k) (s : Slot k) :
    (g t a).atPos ((cyc k).atPos s) = t.atPos (a.atPos s) := by
  simp [g, mul, cyc, cycInv, prv_succ]

/-- g to an integer power (g has order k+1). -/
def gz (t : Board k) (z : Int) (a : Board k) : Board k :=
  iter (g t) (z % ((k+1 : Nat) : Int)).toNat a

/-- Vertices of the quotient. `ord a`: N on a leaf, normalised to leaf 0, and `a` lists
the other slots. `add a`: N in the centre; `a` has M in slot *, i.e. a = A_u. -/
inductive QV (k : Nat)
| ord (a : Board k)
| add (a : Board k) (h : a.atPos none = none)

/-- Quotient steps with their voltage (change of leaf rotation). -/
inductive Step (t : Board k) : QV k → QV k → Int → Prop
| flat (a b : Board k) (i : Fin k) (e : Edge a b i) : Step t (.ord a) (.ord b) 0
| up (a : Board k) (h) (z : Int) : Step t (.ord (gz t z a)) (.add a h) z
| down (a : Board k) (h) (z : Int) : Step t (.add a h) (.ord (gz t z a)) (-z)

/-- A walk through the listed quotient vertices with its total voltage. -/
inductive Trail (t : Board k) : List (QV k) → Int → Prop
| one (q) : Trail t [q] 0
| cons {q q' l s v} (e : Step t q q' s) (r : Trail t (q' :: l) v) : Trail t (q :: q' :: l) (s+v)

/-- Closed walk through every quotient vertex exactly once, with total voltage v. -/
structure QCycle (t : Board k) (l : List (QV k)) (v : Int) : Prop where
  nodup : l.Nodup
  cover : ∀ q, q ∈ l
  closed : ∃ (h : l ≠ []) (a b : Int), Trail t l a ∧ Step t (l.getLast h) (l.head h) b ∧ a + b = v

/-- The relabeling on all n = k+2 letters: fixes N and M, acts as t on the rest. -/
def big (t : Board k) : Board (k+1) where
  atPos
    | none => none
    | some i => some (toFin (t.atPos (ofFin i)))
  inj a b h := by
    cases a <;> cases b <;> simp only [Option.some.injEq, reduceCtorEq] at h ⊢
    have e := congrArg toFin (t.inj _ _ (toFin_inj h))
    rwa [toFin_ofFin, toFin_ofFin] at e
  onto b := by
    cases b with
    | none => exact ⟨none, rfl⟩
    | some i =>
      obtain ⟨a, ha⟩ := t.onto (ofFin i)
      exact ⟨some (toFin a), by simp [ha]⟩

/-- THE LIFT (target; proved in Lift63.lean when STATUS.md says so). -/
def QuotientLift : Prop :=
  ∀ k, 2 ≤ k → ∀ t : Board k, Small t → ∀ l v, QCycle t l v → (v = 1 ∨ v = -1) →
    ∃ L, ∃ w : Fin L → Board (k+1), IsBalanced w ∧ ShiftInvariant w (twist (big t))
end P63.Q

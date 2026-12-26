import Star

/-!
# P63: shared definitions and target statements

Conventions. `m` is the number of leaves and `n = m + 1` the number of letters.
A vertex is a `Star.Board m`: a bijection from slots to letters, both `Option (Fin m)`,
where slot `none` is the center and `some i` is leaf `i`.
`Star.Edge x y i` says that `y` is `x` with the center and leaf `i` exchanged.
Nothing in this file is an assumption: the targets are `def ... : Prop`.
-/
namespace P63
open Star
variable {m L : Nat}

theorem Board.ext {x y : Board m} (h : ∀ a, x.atPos a = y.atPos a) : x = y := by
  cases x; cases y; congr; exact funext h

/-! ## The group of bijections. `mul x y` applies `y` first. -/
def one (m : Nat) : Board m := ⟨id, fun _ _ e => e, fun b => ⟨b, rfl⟩⟩

def mul (x y : Board m) : Board m where
  atPos a := x.atPos (y.atPos a)
  inj a b h := y.inj _ _ (x.inj _ _ h)
  onto b := by
    obtain ⟨a, ha⟩ := x.onto b
    obtain ⟨c, hc⟩ := y.onto a
    exact ⟨c, by rw [hc, ha]⟩

noncomputable def inv (x : Board m) : Board m where
  atPos b := Classical.choose (x.onto b)
  inj a b h := by
    have ha := Classical.choose_spec (x.onto a)
    have hb := Classical.choose_spec (x.onto b)
    rw [← ha, ← hb, h]
  onto a := ⟨x.atPos a, x.inj _ _ (Classical.choose_spec (x.onto (x.atPos a)))⟩

def pow (t : Board m) : Nat → Board m
  | 0 => one m
  | k + 1 => mul t (pow t k)

/-! ## The star graph and its Hamilton cycles -/

/-- Adjacency: some star transposition carries `x` to `y`. The color is the leaf. -/
def Adj (x y : Board m) : Prop := ∃ i, Edge x y i

/-- Cyclic successor of an index; the last index is followed by index `0`. -/
def succ (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Cyclic translation of an index by `s`. -/
def plus (i : Fin L) (s : Nat) : Fin L :=
  ⟨(i.val + s) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- A simple Hamilton cycle: at least three vertices, every vertex exactly once,
cyclically consecutive vertices adjacent (this includes the closing edge). -/
structure IsHamCycle (v : Fin L → Board m) : Prop where
  long : 3 ≤ L
  inj : ∀ i j, v i = v j → i = j
  onto : ∀ x, ∃ i, v i = x
  adj : ∀ i, Adj (v i) (v (succ i))

/-- `c i` is the leaf used by the step from index `i`, closing step included. -/
def Colors (v : Fin L → Board m) (c : Fin L → Fin m) : Prop :=
  ∀ i, Edge (v i) (v (succ i)) (c i)

/-- How many of the `L` cyclic steps use leaf `a`. -/
def uses (c : Fin L → Fin m) (a : Fin m) : Nat :=
  (List.finRange L).countP (fun i => decide (c i = a))

/-- A Hamilton cycle in which every leaf is used equally often. -/
def IsBalanced (v : Fin L → Board m) : Prop :=
  IsHamCycle v ∧ ∃ c, Colors v c ∧ ∀ a b, uses c a = uses c b

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-! ## Parity and sign -/

/-- Order of slots: the center first, then the leaves. -/
def rank : Slot m → Nat
  | none => 0
  | some i => i.val + 1

def slots (m : Nat) : List (Slot m) := none :: (List.finRange m).map some

/-- All pairs of slots `(a,b)` with `a` before `b`. -/
def slotPairs (m : Nat) : List (Slot m × Slot m) :=
  ((slots m).flatMap fun a => (slots m).map fun b => (a, b)).filter
    fun p => decide (rank p.1 < rank p.2)

def inversions (x : Board m) : Nat :=
  (slotPairs m).countP fun p => decide (rank (x.atPos p.2) < rank (x.atPos p.1))

/-- `0` for even bijections and `1` for odd ones. -/
def parity (x : Board m) : Nat := inversions x % 2

def sign (x : Board m) : Int := if parity x = 0 then 1 else -1

/-! ## Symmetries -/

/-- Move the entry at slot `a` to slot `p a`, then relabel letters by `t`:
`(move p t x) (p a) = t (x a)`, see `move_apply`. -/
noncomputable def move (p t x : Board m) : Board m := mul t (mul x (inv p))

/-- One-step forward rotation of the leaves; the center is fixed. -/
def turn (m : Nat) : Board m where
  atPos
    | none => none
    | some i => some (succ i)
  inj a b h := by
    cases a <;> cases b <;> simp only [Option.some.injEq, reduceCtorEq] at h ⊢
    rename_i i j
    simp only [succ, Fin.ext_iff] at *
    have hi := i.isLt
    have hj := j.isLt
    by_cases e : i.val + 1 = m <;> by_cases f : j.val + 1 = m <;>
      simp_all [Nat.mod_eq_of_lt, show ∀ k, k < m → k + 1 ≠ m → k + 1 < m by omega] <;> omega
  onto b := by
    cases b with
    | none => exact ⟨none, rfl⟩
    | some i =>
      have hi := i.isLt
      by_cases e : i.val = 0
      · refine ⟨some ⟨m - 1, by omega⟩, ?_⟩
        simp [succ, Fin.ext_iff, show m - 1 + 1 = m by omega, e]
      · refine ⟨some ⟨i.val - 1, by omega⟩, ?_⟩
        simp [succ, Fin.ext_iff, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

/-- Rotate the leaves one step and relabel by `t`. This is the map `f` of Section 2. -/
noncomputable def twist (t : Board m) : Board m → Board m := move (turn m) t

def iter {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => F (iter F k x)

/-- `F` maps the edge set of the cycle to itself. Reflections are allowed here. -/
def EdgeInvariant (v : Fin L → Board m) (F : Board m → Board m) : Prop :=
  ∀ i, ∃ j, (F (v i) = v j ∧ F (v (succ i)) = v (succ j)) ∨
            (F (v i) = v (succ j) ∧ F (v (succ i)) = v j)

/-- `F` moves every vertex the same number `s` of steps along the cycle. -/
def ShiftInvariant (v : Fin L → Board m) (F : Board m → Board m) : Prop :=
  ∃ s, ∀ i, F (v i) = v (plus i s)

/-- `F` has order exactly `k` as a map on the vertices. -/
def HasOrder (F : Board m → Board m) (k : Nat) : Prop :=
  0 < k ∧ (∀ x, iter F k x = x) ∧ ∀ j, 0 < j → j < k → ∃ x, iter F j x ≠ x

/-- An automorphism of order `m = n - 1`, induced by a leaf permutation `p` and a letter
permutation `t`, that shifts the cycle and is transitive on the colors. -/
def ColorTransitive (v : Fin L → Board m) : Prop :=
  ∃ p t : Board m, p.atPos none = none ∧
    (∀ a b : Fin m, ∃ j, (pow p j).atPos (some a) = some b) ∧
    HasOrder (move p t) m ∧ ShiftInvariant v (move p t)

/-! ## Target statements -/

/-- Theorem 1, classification. `n - 1` leaves, `n` letters. -/
def Classification : Prop :=
  ∀ n, 3 ≤ n → ((∃ L, ∃ v : Fin L → Board (n - 1), IsBalanced v) ↔ n ≠ 4)

/-- Theorem 1, exact frequency in every balanced cycle. -/
def ExactFrequency : Prop :=
  ∀ n, 3 ≤ n → ∀ L, ∀ v : Fin L → Board (n - 1), IsBalanced v →
    ∀ c, Colors v c → ∀ a, uses c a = n * fact (n - 2)

/-- Theorem 1, symmetric solutions. -/
def SymmetricExistence : Prop :=
  ∀ n, 5 ≤ n → ∃ L, ∃ v : Fin L → Board (n - 1), IsBalanced v ∧ ColorTransitive v

/-- The hypotheses on `t` in Theorem 3: two fixed letters and `t^(n-1) = 1`. -/
def Admissible (t : Board m) : Prop :=
  (∃ M N, M ≠ N ∧ t.atPos M = M ∧ t.atPos N = N) ∧ pow t m = one m

/-- Theorem 3, both directions, with edge-set invariance (the weakest reading). -/
def PrescribedSymmetry : Prop :=
  ∀ n, 7 ≤ n → ∀ t : Board (n - 1), Admissible t →
    ((∃ L, ∃ v : Fin L → Board (n - 1), IsHamCycle v ∧ EdgeInvariant v (twist t)) ↔
      sign t = (-1) ^ (n - 2))

/-- Theorem 3, last sentence. -/
def InvariantBalanced : Prop :=
  ∀ n, 7 ≤ n → ∀ t : Board (n - 1), Admissible t →
    ∀ L, ∀ v : Fin L → Board (n - 1), IsHamCycle v → EdgeInvariant v (twist t) →
      IsBalanced v

/-! ### Pieces requested from the other workers -/

/-- Worker 5: sufficiency, as a genuine shift. Implies `SymmetricExistence` for `n ≥ 7`. -/
def Sufficiency : Prop :=
  ∀ m, 6 ≤ m → ∀ t : Board m, Admissible t → parity t = (m - 1) % 2 →
    ∃ L, ∃ v : Fin L → Board m, IsBalanced v ∧ ShiftInvariant v (twist t)

/-- Worker 4: necessity and balance. -/
def Necessity : Prop :=
  ∀ m, 6 ≤ m → ∀ t : Board m, Admissible t →
    ∀ L, ∀ v : Fin L → Board m, IsHamCycle v → EdgeInvariant v (twist t) →
      parity t = (m - 1) % 2 ∧ ShiftInvariant v (twist t) ∧ IsBalanced v

/-- Worker 2: the small cases (`n = 3, 4, 5, 6` is `m = 2, 3, 4, 5`). -/
def SmallCases : Prop :=
  (∃ L, ∃ v : Fin L → Board 2, IsBalanced v) ∧
  (¬ ∃ L, ∃ v : Fin L → Board 3, IsBalanced v) ∧
  (∃ L, ∃ v : Fin L → Board 4, IsBalanced v ∧ ColorTransitive v) ∧
  (∃ L, ∃ v : Fin L → Board 5, IsBalanced v ∧ ColorTransitive v)

/-! ### Lemma 2 (worker 3) -/

/-- Every consecutive pair in the list is adjacent. -/
def IsWalk : List (Board m) → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => Adj x y ∧ IsWalk (y :: l)

structure IsHamPath (l : List (Board m)) (a b : Board m) : Prop where
  first : l.head? = some a
  last : l.getLast? = some b
  nodup : l.Nodup
  all : ∀ x, x ∈ l
  walk : IsWalk l

/-- `{x,y}` is the first, third, fifth, ... edge of the path `l`. -/
def OddEdge (l : List (Board m)) (x y : Board m) : Prop :=
  ∃ i, (l[2 * i]? = some x ∧ l[2 * i + 1]? = some y) ∨
       (l[2 * i]? = some y ∧ l[2 * i + 1]? = some x)

/-- A simple closed walk, given by its distinct vertices in cyclic order. -/
def IsPolygon (q : List (Board m)) : Prop :=
  3 ≤ q.length ∧ q.Nodup ∧ IsWalk q ∧
    ∃ a b, q.head? = some a ∧ q.getLast? = some b ∧ Adj b a

/-- The first, third, fifth, ... edges of the polygon are odd edges of the path. -/
def Supported (l q : List (Board m)) : Prop :=
  ∀ i x y, q[2 * i]? = some x → q[2 * i + 1]? = some y → OddEdge l x y

/-- Lemma 2, with `r = m + 1 ≥ 4`. -/
def SupportedLaceability : Prop :=
  ∀ m, 3 ≤ m → ∀ a b : Board m, parity a ≠ parity b →
    ∀ req : List Nat, (∀ r ∈ req, r = 6 ∨ r = 8) → req.length * 24 ≤ fact (m + 1) →
      ∃ (l : List (Board m)) (qs : List (List (Board m))),
        IsHamPath l a b ∧ qs.map List.length = req ∧
        (∀ q ∈ qs, IsPolygon q ∧ Supported l q) ∧ qs.flatten.Nodup

end P63

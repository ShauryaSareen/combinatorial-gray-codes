import Std

namespace Gray06D
set_option linter.unusedVariables false
/-- Simultaneous left rotation by i in one n-bit block. -/
def rol (n x i : Nat) : Nat :=
  ((x <<< i) ||| (x >>> (n-i))) % (1 <<< n)

structure Action where
  width : Nat
  period : Nat
  rotate : Nat → Nat → Nat

def ring (n : Nat) : Action := ⟨n,n,rol n⟩
def triples : Action := ⟨6,3,fun x i =>
  rol 3 (x % 8) i + 8 * rol 3 (x / 8) i⟩
def oneFlip (x y : Nat) : Bool :=
  let d := x ^^^ y
  (d != 0) && ((d &&& (d-1)) == 0)

def representatives (g : Action) (keep : Nat → Bool) : List Nat :=
  (List.range (1 <<< g.width)).filter fun x =>
    keep x && (List.range g.period).all fun i => x ≤ g.rotate x i
def free (g : Action) (x : Nat) : Bool :=
  (List.range g.period).all fun i => i == 0 || g.rotate x i != x
def band9 (x : Nat) : Bool := x != 0 && x != 511
def whole (_ : Nat) : Bool := true

/-- The consecutive edges of a nonclosed list. -/
def steps (L : List Nat) : List (Nat × Nat) := L.zip L.tail
def walkB (L : List Nat) : Bool :=
  (steps L).all fun e => oneFlip e.1 e.2
def Walk (L : List Nat) : Prop :=
  ∀ e ∈ steps L, oneFlip e.1 e.2 = true
theorem walk_sound {L} (h : walkB L = true) : Walk L :=
  List.all_eq_true.mp h

/-- A certificate chooses the rotation of each representative, in order. -/
def aligned (g : Action) (P T : List Nat) := List.zipWith g.rotate P T
def valid (g : Action) (P T : List Nat) : Bool :=
  T.length == P.length && T.all (· < g.period)
def closed (g : Action) (P T : List Nat) (a : Nat) :=
  let R := aligned g P T
  R ++ [g.rotate (R.headD 0) a]

def Lift (g : Action) (P : List Nat) (a : Nat) : Prop :=
  ∃ T : List Nat, T.length = P.length ∧ (∀ i ∈ T, i < g.period) ∧
    Walk (closed g P T a)
def LiftPath (g : Action) (P : List Nat) : Prop :=
  ∃ T : List Nat, T.length = P.length ∧ (∀ i ∈ T, i < g.period) ∧
    Walk (aligned g P T)
def Universal (g : Action) (keep : Nat → Bool) (P : List Nat) : Prop :=
  P.Perm (representatives g keep) ∧ ∀ a < g.period, Lift g P a
def HamiltonPath (g : Action) (keep : Nat → Bool) (P : List Nat) : Prop :=
  P.Perm (representatives g keep) ∧ LiftPath g P

theorem valid_sound {g P T} (h : valid g P T = true) :
    T.length = P.length ∧ ∀ i ∈ T, i < g.period := by
  simpa [valid,List.all_eq_true] using h

def verifyLift (g : Action) (P T : List Nat) (a : Nat) :=
  valid g P T && walkB (closed g P T a)
def verifyPath (g : Action) (P T : List Nat) :=
  valid g P T && walkB (aligned g P T)
def verifyAll (g : Action) (P : List Nat) (W : List (List Nat)) :=
  (List.range g.period).all fun a => verifyLift g P (W[a]?.getD []) a

theorem verifyAll_sound {g P W} (h : verifyAll g P W = true) :
    ∀ a < g.period, Lift g P a := by
  intro a ha
  have h' := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  change (valid g P _ && walkB _) = true at h'
  rw [Bool.and_eq_true] at h'
  exact ⟨_, (valid_sound h'.1).1,(valid_sound h'.1).2,walk_sound h'.2⟩

theorem verifyPath_sound {g P T} (h : verifyPath g P T = true) : LiftPath g P := by
  unfold verifyPath at h
  rw [Bool.and_eq_true] at h
  exact ⟨T, (valid_sound h.1).1,(valid_sound h.1).2,walk_sound h.2⟩

def place (x : Nat) : List Nat → List Nat
| [] => [x]
| y::ys => if x ≤ y then x::y::ys else y::place x ys

theorem place_perm (x : Nat) (L : List Nat) : (x::L).Perm (place x L) := by
  induction L with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [place]
    split
    · exact .refl _
    · exact (List.Perm.swap y x ys).trans (.cons _ ih)

def sorted : List Nat → List Nat
| [] => []
| x::xs => place x (sorted xs)

theorem sort_perm (L : List Nat) : L.Perm (sorted L) := by
  induction L with
  | nil => exact .refl _
  | cons x xs ih => exact (List.Perm.cons x ih).trans (place_perm x _)

theorem perm_of_sorted {P V : List Nat} (h : sorted P = V) : P.Perm V :=
  h ▸ sort_perm P

def neighbours (g : Action) (keep : Nat → Bool) (x : Nat) :=
  (representatives g keep).filter fun y =>
    (List.range g.period).any fun i => oneFlip x (g.rotate y i)

/-- Both directions of an unordered star. -/
def uses (P : List Nat) (x y : Nat) : Bool :=
  (steps P).any fun e => e == (x,y) || e == (y,x)
def star (g : Action) (keep : Nat → Bool) (x dropped : Nat) (P : List Nat) : Prop :=
  dropped ∈ neighbours g keep x ∧
  ∀ y ∈ neighbours g keep x, uses P x y = true ↔ y ≠ dropped
def Stars (P : List Nat) (u v : Nat) : Prop :=
  star (ring 9) band9 73 u P ∧ star (ring 9) band9 219 v P
def loop (P : List Nat) := P ++ [P.headD 0]
def inOrder (P : List Nat) := P.idxOf 73 < P.idxOf 219
end Gray06D

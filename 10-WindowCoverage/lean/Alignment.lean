import Std
/- Section 10 of Single-Site-Edits, v2. No mathlib dependency. -/
namespace Alignment
inductive S where | A | B | C
  deriving DecidableEq
open S

-- A,B,C stand for 0,1,2 in the manuscript.
def L : Nat → S → S
  | 0, B => C
  | 0, _ => B
  | 1, A => B
  | _, _ => A

def R : Nat → S → S
  | 0, C => C
  | 0, _ => B
  | 1, A => C
  | _, _ => A

def G : S → S → Bool
  | A, B | B, C | C, A | C, B => true
  | _, _ => false

-- States of 1 u 0^b z, where u has length a and z starts with 1 in state x.
-- Peel u from the right. A 0 lengthens the gap. A 1 closes the gap.
def outputs (f : Nat → S → S) : Nat → Nat → S → List S
  | 0, b, x => [f b x]
  | a+1, b, x => outputs f a (b+1) x ++ outputs f a 0 (f b x)

def works (a b : Nat) (l r : S) : Bool :=
  (outputs R a b r).any (G l) || (outputs L b a l).any (fun s => G s r)

theorem appendAny (p : S → Bool) (xs ys : List S) :
    (xs ++ ys).any p = (xs.any p || ys.any p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.any_cons, ih, Bool.or_assoc]

set_option maxHeartbeats 4000000
-- Three free bits already suffice for either placement alone.
theorem right (n b : Nat) (l r : S) :
    (outputs R (n+3) b r).any (G l) = true := by
  induction n generalizing b r with
  | zero =>
    match b with
    | 0 | 1 | _+2 => cases l <;> cases r <;> rfl
  | succ n ih =>
    rw [Nat.succ_add, outputs, appendAny, ih]
    rfl

theorem left (n a : Nat) (l r : S) :
    (outputs L (n+3) a l).any (fun s => G s r) = true := by
  induction n generalizing a l with
  | zero =>
    match a with
    | 0 | 1 | _+2 => cases l <;> cases r <;> rfl
  | succ n ih =>
    rw [Nat.succ_add, outputs, appendAny, ih]
    rfl

theorem alignment (a b : Nat) (l r : S) : works a b l r = true := by
  match a, b with
  | n+3, b => unfold works; rw [right]; rfl
  | a, n+3 => unfold works; rw [left]; simp
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => cases l <;> cases r <;> rfl

#print axioms alignment

-- Bits are stored nearest to z first. For the R placement this is the
-- left-to-right order on the physical board. For L it is reversed.
def score (f : Nat → S → S) : List Bool → Nat → S → S
  | [], b, x => f b x
  | false :: bits, b, x => score f bits (b+1) x
  | true :: bits, b, x => score f bits 0 (f b x)

theorem realize (f : Nat → S → S) (a b : Nat) (x y : S)
    (h : y ∈ outputs f a b x) :
    ∃ bits : List Bool, bits.length = a ∧ score f bits b x = y := by
  induction a generalizing b x with
  | zero =>
    rw [outputs, List.mem_singleton] at h
    exact ⟨[], rfl, h.symm⟩
  | succ a ih =>
    rw [outputs, List.mem_append] at h
    cases h with
    | inl h =>
      obtain ⟨u, len, eq⟩ := ih _ _ h
      exact ⟨false :: u, by simp [len], eq⟩
    | inr h =>
      obtain ⟨u, len, eq⟩ := ih _ _ h
      exact ⟨true :: u, by simp [len], eq⟩

theorem exists_fill (a b : Nat) (l r : S) :
    (∃ u : List Bool, u.length = a ∧ G l (score R u b r) = true) ∨
    (∃ u : List Bool, u.length = b ∧ G (score L u a l) r = true) := by
  have h := alignment a b l r
  rw [works, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  cases h with
  | inl h =>
    obtain ⟨y, hy, good⟩ := h
    obtain ⟨u, len, eq⟩ := realize R a b r y hy
    exact Or.inl ⟨u, len, by rw [eq]; exact good⟩
  | inr h =>
    obtain ⟨y, hy, good⟩ := h
    obtain ⟨u, len, eq⟩ := realize L b a l y hy
    exact Or.inr ⟨u, len, by rw [eq]; exact good⟩

#print axioms exists_fill
end Alignment

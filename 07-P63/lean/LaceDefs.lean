import Std
/-!
# Supported Hamilton laceability: definitions

Positions `P`, letters `L`, words `P → L`. `c` is the center. `A` lists the
active leaves. Every other position is frozen, so the same statement serves the
whole star graph and each of its layers, without any reindexing.
-/
namespace Lace
variable {P L V : Type}

/-- Exchange the letters in positions `c` and `i`. -/
def sw [DecidableEq P] (c i : P) (x : P → L) : P → L :=
  fun p => if p = c then x i else if p = i then x c else x p

/-- `y` arises from `x` by a star transposition at an active leaf. -/
def Adj [DecidableEq P] (c : P) (A : List P) (x y : P → L) : Prop :=
  ∃ i, i ∈ A ∧ y = sw c i x

/-- Words agreeing with `u` on the frozen positions and rearranging the letters
of `u` on the active ones. -/
def Region (c : P) (A : List P) (u x : P → L) : Prop :=
  (∀ p, p ∉ c :: A → x p = u p) ∧ ((c :: A).map x).Perm ((c :: A).map u)

/-- The first, third, fifth, ... edges of a list of vertices, in order. -/
def pairs : List V → List (V × V)
  | a :: b :: t => (a, b) :: pairs t
  | _ => []

/-- Consecutive entries are related. -/
def Chain (E : V → V → Prop) : List V → Prop
  | a :: b :: t => E a b ∧ Chain E (b :: t)
  | _ => True

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `p` is a Hamilton path from `u` to `v` of the graph `E` on the set `X`, and
`G` lists pairwise disjoint simple polygons of the given sizes whose first,
third, ... edges are odd edges of `p` (in one direction or the other). -/
structure Laced {V : Type} (E : V → V → Prop) (X : V → Prop) (u v : V) (sizes : List Nat)
    (p : List V) (G : List (List V)) : Prop where
  first : p.head? = some u
  last : p.getLast? = some v
  nodup : p.Nodup
  cover : ∀ x, x ∈ p ↔ X x
  chain : Chain E p
  even : p.length % 2 = 0
  sizes : G.map List.length = sizes
  disjoint : G.flatten.Nodup
  edges : ∀ g, g ∈ G → Chain E g
  closed : ∀ g, g ∈ G → ∀ a b, g.head? = some a → g.getLast? = some b → E b a
  within : ∀ g, g ∈ G → ∀ x, x ∈ g → x ∈ p
  support : ∀ g, g ∈ G → ∀ a b, (a, b) ∈ pairs g → (a, b) ∈ pairs p ∨ (b, a) ∈ pairs p

/-- Lemma 2 of the manuscript. `par` is any two-coloring alternating along the
edges of the region. -/
def Statement : Prop :=
  ∀ (P L : Type) [DecidableEq P] [DecidableEq L] (c : P) (A : List P) (u v : P → L)
    (par : (P → L) → Bool) (sizes : List Nat),
    (c :: A).Nodup → 4 ≤ (c :: A).length → ((c :: A).map u).Nodup →
    (∀ x, Region c A u x → ∀ i, i ∈ A → par (sw c i x) = !par x) →
    Region c A u v → par u ≠ par v →
    (∀ s, s ∈ sizes → s = 6 ∨ s = 8) → sizes.length ≤ fact (c :: A).length / 24 →
    ∃ p G, Laced (Adj c A) (Region c A u) u v sizes p G ∧ p.length = fact (c :: A).length
end Lace

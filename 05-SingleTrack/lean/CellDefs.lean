import Double
/-! Shared definitions for Paper 05: words of length n = m*p as periodic streams.

Conventions (F1-07, for F1-08).
* A word is a stream `x : W` with `Per x (m*p)`. Rotation is `R x i`.
* `row m x r` is the r-th row of the stream, r < m, read as a p-periodic stream.
  Rows with r ≥ m make sense: `row m x (r+m) = R (row m x r) 1`.
* `turn m p r x` replaces row r%m by its matched partner. It is the flip of
  one cube coordinate, hence one bit of the word.
* A cell is the set of words obtained from one word by turns. It is a cube of
  dimension `height m p x`. The coordinates are the active rows.
* The tour is built on streams; `StreamTour` transfers to `PrimeTracks.Tour`. -/
namespace RowCell
open DD RowPair LocalCube
open scoped Classical

def row (m : Nat) (x : W) (r : Nat) : W := fun j => x (r+m*j)

/-- The matched partner of a row. Rows without one (constants) are fixed. -/
noncomputable def mate (p : Nat) (x : W) : W :=
  if h : ∃ y, Link p x y then Classical.choose h else x

def On (m p : Nat) (x : W) (r : Nat) : Prop := Active p (row m x r)

noncomputable def turn (m p r : Nat) (x : W) : W := fun i =>
  if i%m=r%m then mate p (row m x (i%m)) (i/m) else x i

/-- Same cube. Both words are periodic, rows agree or are partners. -/
def SameCell (m p : Nat) (x y : W) : Prop :=
  Per x (m*p) ∧ Per y (m*p) ∧
  ∀ r, r<m → row m y r=row m x r ∨ row m y r=mate p (row m x r)

noncomputable def activeRows (m p : Nat) (x : W) : List Nat :=
  (List.range m).filter (fun r => decide (On m p x r))
noncomputable def height (m p : Nat) (x : W) : Nat := (activeRows m p x).length

/-- Full period. -/
def Full (n : Nat) (x : W) : Prop := Per x n ∧ ∀ i, i<n → R x i=x → i=0

/-- Canonical word of a cell: every active row has odd weight. -/
noncomputable def base (m p : Nat) (x : W) : W := fun i =>
  if P (row m x (i%m)) p=false then mate p (row m x (i%m)) (i/m) else x i

/-- All words of the cell of x lie on T, each once, from x to y by single flips. -/
def CellPath (m p : Nat) (x y : W) (T : List W) : Prop :=
  Trail (m*p) x T y ∧ T.Nodup ∧ ∀ w, w∈T ↔ SameCell m p x w

/-- Cyclic tour on full-period necklaces, in streams, closing after rotation d. -/
def StreamTour (n d : Nat) : Prop := ∃ x y T,
  Trail n x T y ∧ Edge y (R x d) n ∧ (∀ w∈T, Full n w) ∧ T.Nodup ∧
  (∀ v∈T, ∀ w∈T, ∀ i, R v i=w → v=w) ∧
  (∀ w, Full n w → ∃ v∈T, ∃ i, R v i=w)

/-- One cell from each rotation class of cells of positive height. -/
def CellSystem (m p : Nat) (C : List W) : Prop :=
  (∀ c∈C, Per c (m*p) ∧ 0<height m p c) ∧
  C.Pairwise (fun c d => ∀ i, ¬SameCell m p (R c i) d) ∧
  ∀ w, Per w (m*p) → 0<height m p w → ∃ c∈C, ∃ i, SameCell m p (R c i) w

/-- The word whose rows are the singletons at stream position p-1
(physical positions 0,...,m-1). Its cell is the root for offset one. -/
def rootWord (m p : Nat) : W := fun j => decide (m*p-m≤j%(m*p))

end RowCell

import Std
namespace P17Block

/- Codes are integers written in 19 bits. Bit positions are counted from the right. -/
def inv (w : Nat) : Nat :=
  let a := w ^^^ (w >>> 1)
  let b := a ^^^ (a >>> 2)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 8)
  d ^^^ (d >>> 16)
def rot (w j : Nat) := ((w <<< j) ||| (w >>> (19-j))) % 524288
def rank (w : Nat) := (List.range 19).foldl (fun a j => max a (inv (rot w j))) 0
def wt (w : Nat) := ((List.range 19).filter w.testBit).length
def flip (w j : Nat) := w ^^^ (1 <<< j)
def band (w : Nat) := 8 ≤ wt w ∧ wt w ≤ 11
def before (a b : Nat) := rank b < rank a
def consecutive (a b : Nat) :=
  before a b ∧ ¬∃ z : Nat, 0<z ∧ z<524288 ∧ before a z ∧ before z b
def old (a b : Nat) := consecutive a b ∨ consecutive b a
def x : Nat := 276675
def separator : Nat := 276674
set_option maxHeartbeats 3000000
theorem base : wt x=8 ∧ rank x=512130 ∧ wt separator=7 ∧ rank separator=512131 := by
  decide +kernel

theorem scan : (List.range 19).all (fun j =>
    decide (wt (flip x j)=7 ∨
      (wt (flip x j)=9 ∧ 512133 ≤ rank (flip x j)))) = true := by
  decide +kernel

theorem forcedBackward {j : Nat} (hj : j<19) (legal : band (flip x j)) :
    wt (flip x j)=9 ∧ before (flip x j) x ∧ ¬old x (flip x j) := by
  have h := of_decide_eq_true ((List.all_eq_true.mp scan) j (List.mem_range.mpr hj))
  obtain ⟨_,u,_,v⟩ := base
  rcases h with h|⟨a,b⟩
  · unfold band at legal;omega
  have t : before (flip x j) x := by unfold before;omega
  refine ⟨a,t,?_⟩
  rintro (p|q)
  · exact Nat.lt_asymm t p.1
  exact q.2 ⟨separator,by decide,by decide,by unfold before;omega,by unfold before;omega⟩

/-- A list of incident edge occurrences may include repeated flips.
Every legal occurrence at the witness is a new, backward addition. -/
theorem blocked (L : List Nat) (degree : L.length=2)
    (legal : ∀ j∈L,j<19 ∧ band (flip x j))
    (rule : ∀ j∈L, old x (flip x j) ∨ before x (flip x j)) : False := by
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil L (by intro e;rw [e] at degree;contradiction)
  obtain ⟨u,v⟩ := legal _ m
  obtain ⟨_,a,b⟩ := forcedBackward u v
  exact Nat.lt_asymm a ((rule _ m).resolve_left b)
end P17Block
#print axioms P17Block.blocked

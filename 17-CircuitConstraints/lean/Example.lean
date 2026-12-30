import Std
namespace SixSwitch
def label (i : Nat) : Nat := [6,3,4,1,0,7,1,2,5,4,6,7,5,0,3,2][i]?.getD 8
def mate (i : Nat) : Nat := [10,14,9,6,13,11,3,15,12,2,0,5,8,4,1,7][i]?.getD 16
def next (m i : Nat) : Nat := ((if m.testBit (label i) then mate i else i)+1)%16
def tour (m : Nat) : Nat → Nat → Bool
  | 0, i => i == 0
  | k+1, i => i != 0 && tour m k (next m i)
/-- First return to slot zero after exactly 16 steps. -/
def passes (m : Nat) := tour m 15 (next m 0)
def joint (m : Nat) := passes m && passes (m+192)
set_option maxHeartbeats 4000000
theorem pairing : ∀ i : Fin 16, mate i < 16 ∧ mate (mate i) = i.val ∧
    mate i ≠ i.val ∧ label i = label (mate i) := by decide +kernel
theorem onlyTwo : ∀ m : Fin 64, joint m = true ↔ m.val = 0 ∨ m.val = 63 := by decide +kernel
def swap (i j u : Nat) := if u=i then j else if u=j then i else u
theorem two : ∀ i : Fin 16, next 192 i = next 0 (swap 0 10 (swap 5 11 i)) := by decide +kernel
theorem notOne : ¬ ∃ u v : Fin 16, ∀ i : Fin 16, next 192 i = next 0 (swap u v i) := by
  rintro ⟨u,v,h⟩
  have a := h 0
  have b := h 5
  have c := h 10
  have d := h 11
  have ne (i : Fin 16) (p : next 192 i ≠ next 0 i) : i.val = u.val ∨ i.val = v.val := by
    by_cases e : i.val = u.val
    · exact Or.inl e
    by_cases f : i.val = v.val
    · exact Or.inr f
    exact False.elim (p (by simpa [swap,e,f] using h i))
  have x := ne 0 (by decide)
  have y := ne 5 (by decide)
  have z := ne 10 (by decide)
  simp at x y z
  omega
end SixSwitch
#print axioms SixSwitch.onlyTwo
#print axioms SixSwitch.notOne

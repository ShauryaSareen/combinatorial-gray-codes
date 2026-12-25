import Lift
namespace Gray06D

/-- A cyclic bit-permutation action, extended to natural words by leaving
higher bits alone. Laws only, no Hamilton cycle assumption. -/
structure Cyclic (g : Action) (r : Nat → Nat → Nat) : Prop where
  size : 1 < g.period
  id : ∀ x, r 0 x = x
  mul : ∀ i j x, r i (r j x) = r (i+j) x
  reduce : ∀ i x, r i x = r (i%g.period) x
  preserve : ∀ i x, x < (1 <<< g.width) → r i x < (1 <<< g.width)
  agrees : ∀ i x, i < g.period → x < (1 <<< g.width) → g.rotate x i = r i x
  edge : ∀ i x y, oneFlip x y = true → oneFlip (r i x) (r i y) = true

def FreeWord (g : Action) (x : Nat) := x < (1 <<< g.width) ∧ free g x = true
def Canon (r : Nat → Nat → Nat) (x : Nat) := ∀ i, x ≤ r i x

namespace Cyclic
variable {g : Action} {r : Nat → Nat → Nat} (A : Cyclic g r)
include A

theorem pos : 0 < g.period := Nat.lt_trans Nat.zero_lt_one A.size
theorem full (x) : r g.period x = x := by rw [A.reduce,Nat.mod_self,A.id]
theorem undo {i} (hi : i < g.period) (x) : r (g.period-i) (r i x) = x := by
  rw [A.mul,Nat.sub_add_cancel (Nat.le_of_lt hi),A.full]
theorem commute (i j x) : r i (r j x) = r j (r i x) := by
  rw [A.mul,A.mul,Nat.add_comm i j]

theorem inj (i x y) (he : r i x = r i y) : x = y := by
  rw [A.reduce i x,A.reduce i y] at he
  have h := Nat.mod_lt i A.pos
  rw [← A.undo h x, ← A.undo h y, he]

theorem free_test {x} (hx : x < (1 <<< g.width)) :
    free g x = true ↔ ∀ i < g.period, r i x = x → i = 0 := by
  simp only [free,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro h i hi eq
    exact (h i hi).resolve_right (fun ne => ne ((A.agrees i x hi hx).trans eq))
  · intro h i hi
    rw [A.agrees i x hi hx]
    by_cases he : r i x = x
    · exact Or.inl (h i hi he)
    · exact Or.inr he

theorem invariant {x} (hx : FreeWord g x) (i) : FreeWord g (r i x) := by
  have b := A.preserve i x hx.1
  refine ⟨b,(A.free_test b).mpr ?_⟩
  intro j hj eq
  rw [A.commute j i] at eq
  exact (A.free_test hx.1).mp hx.2 j hj (A.inj i _ _ eq)

theorem free_disjoint {x} (hx : FreeWord g x) {i j} (hi : i < g.period) (hj : j < g.period)
    (eq : r i x = r j x) : i = j := by
  have aux : ∀ a b, a ≤ b → b < g.period → r a x = r b x → b = a := by
    intro a b hab hb h
    have h' : r (b-a) x = x := by
      apply A.inj a
      rw [A.mul,Nat.add_sub_of_le hab,h]
    have := (A.free_test hx.1).mp hx.2 (b-a) (by omega) h'
    omega
  rcases Nat.le_total i j with h|h
  · exact (aux i j h hj eq).symm
  · exact aux j i h hi eq.symm

theorem rep_iff {x} : x ∈ representatives g (free g) ↔ FreeWord g x ∧ Canon r x := by
  simp only [representatives,List.mem_filter,List.mem_range,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨b,h,hm⟩
    refine ⟨⟨b,h⟩,fun i => ?_⟩
    rw [A.reduce i x,← A.agrees _ x (Nat.mod_lt i A.pos) b]
    exact hm _ (Nat.mod_lt i A.pos)
  · rintro ⟨⟨b,h⟩,c⟩
    exact ⟨b,h,fun i hi => by rw [A.agrees _ _ hi b];exact c i⟩

theorem rep_eq {x y i j} (hx : Canon r x) (hy : Canon r y)
    (he : r i x = r j y) : x = y := by
  have aux : ∀ a b u v, Canon r a → r u a = r v b → a ≤ b := by
    intro a b u v ca h
    rw [A.reduce v b] at h
    have e := A.undo (Nat.mod_lt v A.pos) b
    rw [← h,A.mul] at e
    exact e ▸ ca _
  exact Nat.le_antisymm (aux x y i j hx he) (aux y x j i hy he.symm)

theorem exists_rep {x} (hx : FreeWord g x) :
    ∃ y ∈ representatives g (free g), ∃ j < g.period, r j x = y := by
  let O := (List.range g.period).map fun i => r i x
  have hm : ∀ i, r i x ∈ O := by
    intro i
    exact List.mem_map.mpr ⟨i%g.period,List.mem_range.mpr (Nat.mod_lt i A.pos),(A.reduce i x).symm⟩
  have hn : O ≠ [] := by
    have h := hm 0
    intro eq
    rw [eq] at h
    contradiction
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp (List.min_mem hn)
  refine ⟨O.min hn,A.rep_iff.mpr ⟨ej ▸ A.invariant hx j,fun i => ?_⟩,
    j,List.mem_range.mp hj,ej⟩
  have hh : r i (O.min hn) ∈ O := by rw [← ej,A.mul]; exact hm _
  exact List.min_le_of_mem hh
end Cyclic
end Gray06D

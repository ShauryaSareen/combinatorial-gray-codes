import Columns
namespace Gray06D

/-- One generator lift suffices to obtain a full-period single-track cycle.
Cyclic contains the rotation-action hypotheses, not an existence hypothesis
for any combinatorial traversal. -/
theorem toSingleTrack {n : Nat} {r : Nat → Nat → Nat} {P : List Nat}
    (A : Cyclic (ring n) r)
    (p : P.Perm (representatives (ring n) (free (ring n))))
    (h : P ≠ []) (l : Lift (ring n) P 1) :
    ∃ R, RawCycle (FreeWord (ring n)) R ∧ SingleTrack n R ∧ R.length = n * P.length := by
  obtain ⟨B,lb,hb⟩ := A.transfer p h l
  have bounds : ∀ x ∈ B, x < (1 <<< n) := by
    intro x hx
    have mem : x ∈ develop r B n := develop_mem.mpr ⟨0,A.pos,x,hx,A.id x⟩
    exact ((hb.2.2.1 x).mp mem).1
  have eq : develop r B n = develop (turn n) B n := by
    unfold develop
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro x hx
    exact (A.agrees i x (List.mem_range.mp hi) (bounds x hx)).symm
  refine ⟨develop r B n,hb,?_,by rw [develop_length,lb]⟩
  rw [eq]
  exact column_shift (by simpa only [Nat.one_shiftLeft] using bounds)

/-- Arithmetic check needed at the exceptional small prime. -/
theorem smallLeaf (m p : Nat) (hm : m ≤ 19) (hp : p ≤ 7) :
    2*m*p + 4*11 + 4 < 2^(11-2) - 1 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hp
  omega

/-- Large prime leaf bound used in the mirrored matching insertion.
This holds at every integer q ≥ 13, independently of primality. -/
theorem largeLeaf (q : Nat) (hq : 13 ≤ q) :
    4*q*q + 4*q + 4 < 2^(q-2) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc]
    generalize e : 13+k=q at ih ⊢
    have hq : 13 ≤ q := by omega
    rw [show q + 1 - 2 = (q-2)+1 by omega, Nat.pow_succ]
    have z := Nat.mul_le_mul_left (4*q) hq
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

theorem highLeaf (q m p : Nat) (hq : 13 ≤ q) (hm : m ≤ 2*q) (hp : p ≤ q) :
    2*m*p + 4*q + 4 < 2^(q-2) - 1 := by
  have e : 2*m*p ≤ 4*q*q := by
    apply Nat.mul_le_mul _ hp
    omega
  have h := largeLeaf q hq
  omega
end Gray06D

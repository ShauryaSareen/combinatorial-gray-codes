import Sufficiency63
import Bridge
/-! Theorem 3, necessity. A Hamilton cycle whose edge set is invariant under the twist:
reflections are excluded, the induced map is a genuine shift of order exactly m,
its step is even, and so t has the parity of the leaf rotation. -/
namespace P63.Q
open Star
variable {m L : Nat}

theorem mod_cancel {a b c : Nat} (h : (a + c) % L = (b + c) % L) (ha : a < L) (hb : b < L) : a = b := by
  have := P63.plus_inj (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (s := c) (Fin.ext h)
  exact congrArg Fin.val this
theorem succ_eq_plus (i : Fin L) : succ i = plus i 1 := rfl
theorem succ_inj {i j : Fin L} (h : succ i = succ j) : i = j := P63.plus_inj (s := 1) h
theorem plus_ne (hL : 3 ≤ L) (i : Fin L) : succ (succ i) ≠ i := by
  intro e
  have e := congrArg Fin.val e
  have := i.isLt
  simp only [succ, Nat.mod_add_mod] at e
  have h : (2 + i.val) % L = (0 + i.val) % L := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt this, Nat.add_comm]; exact e
  have := mod_cancel h (by omega) (by omega)
  omega

/-- An automorphism of an L-cycle, L ≥ 3, is a rotation or an involution. -/
theorem cycle_map (hL : 3 ≤ L) (f : Fin L → Fin L) (inj : ∀ i j, f i = f j → i = j)
    (adj : ∀ i, f (succ i) = succ (f i) ∨ f i = succ (f (succ i))) :
    (∃ s, ∀ i, f i = plus i s) ∨ ∀ i, f (f i) = i := by
  let o : Fin L := ⟨0, by omega⟩
  have o_plus (i : Fin L) : plus o i.val = i := Fin.ext (by simp [plus, o, Nat.mod_eq_of_lt i.isLt])
  have step (n : Nat) : plus o (n+1) = succ (plus o n) := by rw [succ_eq_plus, P63.plus_plus]
  have up_next (i) (h : f (succ i) = succ (f i)) : f (succ (succ i)) = succ (f (succ i)) := by
    rcases adj (succ i) with e | e
    · exact e
    · rw [h] at e
      exact absurd (inj _ _ (succ_inj e)).symm (plus_ne hL i)
  have down_next (i) (h : f i = succ (f (succ i))) : f (succ i) = succ (f (succ (succ i))) := by
    rcases adj (succ i) with e | e
    · rw [← h] at e
      exact absurd (inj _ _ e) (plus_ne hL i)
    · exact e
  rcases adj o with h | h
  · left
    refine ⟨(f o).val, ?_⟩
    have all (n : Nat) : f (plus o (n+1)) = succ (f (plus o n)) := by
      induction n with
      | zero => rw [step, show plus o 0 = o from Fin.ext (by simp [plus, o])]; exact h
      | succ n ih => rw [step (n+1), step n]; rw [step n] at ih; exact up_next _ ih
    have all2 (n : Nat) : f (plus o n) = plus (f o) n := by
      induction n with
      | zero =>
        rw [show plus o 0 = o from Fin.ext (by simp [plus, o])]
        exact Fin.ext (by simp [plus, Nat.mod_eq_of_lt (f o).isLt])
      | succ n ih => rw [all, ih, succ_eq_plus, P63.plus_plus]
    intro i
    conv => lhs; rw [← o_plus i, all2]
    apply Fin.ext; simp only [plus]; rw [Nat.add_comm]
  · right
    have all (n : Nat) : f (plus o n) = succ (f (plus o (n+1))) := by
      induction n with
      | zero => rw [step, show plus o 0 = o from Fin.ext (by simp [plus, o])]; exact h
      | succ n ih => rw [step (n+1), step n]; rw [step n] at ih; exact down_next _ ih
    have all2 (n : Nat) : plus (f (plus o n)) n = f o := by
      induction n with
      | zero =>
        rw [show plus o 0 = o from Fin.ext (by simp [plus, o])]
        exact Fin.ext (by simp [plus, Nat.mod_eq_of_lt (f o).isLt])
      | succ n ih =>
        rw [all, succ_eq_plus, P63.plus_plus, Nat.add_comm 1 n] at ih; exact ih
    intro i
    have a := all2 i.val
    have b := all2 (f i).val
    rw [o_plus] at a b
    have c := congrArg Fin.val (b.trans a.symm)
    simp only [plus] at c
    apply Fin.ext
    rw [Nat.add_comm (f i).val] at c
    exact mod_cancel c (f (f i)).isLt i.isLt

/-- Reflections are impossible: edge invariance is a shift. -/
theorem edge_shift (hm : 3 ≤ m) {t : Board m} (ht : Admissible t) {v : Fin L → Board m}
    (h : IsHamCycle v) (e : EdgeInvariant v (twist t)) : ShiftInvariant v (twist t) := by
  let f : Fin L → Fin L := fun i => Classical.choose (h.onto (twist t (v i)))
  have hf (i) : v (f i) = twist t (v i) := Classical.choose_spec (h.onto (twist t (v i)))
  have inj (i j) (q : f i = f j) : i = j := by
    have := congrArg v q
    rw [hf, hf] at this
    exact h.inj _ _ (move_inj this)
  have adj (i) : f (succ i) = succ (f i) ∨ f i = succ (f (succ i)) := by
    obtain ⟨j, ⟨a, b⟩ | ⟨a, b⟩⟩ := e i <;> rw [← hf] at a b
    · left; rw [h.inj _ _ a, h.inj _ _ b]
    · right; rw [h.inj _ _ a, h.inj _ _ b]
  rcases cycle_map h.long f inj adj with ⟨s, hs⟩ | r
  · exact ⟨s, fun i => by rw [← hf, hs]⟩
  · obtain ⟨⟨M, N, ne, hM, hN⟩, _⟩ := ht
    have o : Fin L := ⟨0, by have := h.long; omega⟩
    refine absurd ?_ (P63.twist_free ne hM hN (v o) (j := 2) (by omega) (by omega))
    simp only [iter]
    rw [← hf, ← hf, r]

theorem iter_shift {F : Board m → Board m} {v : Fin L → Board m} {s : Nat}
    (hs : ∀ i, F (v i) = v (plus i s)) (n : Nat) (i : Fin L) : iter F n (v i) = v (plus i (n*s)) := by
  induction n with
  | zero => simp only [iter, Nat.zero_mul]; rw [plus_zero]
  | succ n ih => simp only [iter]; rw [ih, hs, P63.plus_plus, Nat.succ_mul]

/-- The induced rotation of the cycle has order exactly m. -/
theorem shift_order (hm : 0 < m) {t : Board m} (ht : Admissible t) {v : Fin L → Board m}
    (h : IsHamCycle v) {s : Nat} (hs : ∀ i, twist t (v i) = v (plus i s)) :
    (m*s) % L = 0 ∧ ∀ j, 0 < j → j < m → (j*s) % L ≠ 0 := by
  have o : Fin L := ⟨0, by have := h.long; omega⟩
  have L0 := o.isLt
  constructor
  · have a := iter_shift hs m o
    rw [(ht.hasOrder hm).2.1] at a
    have b := congrArg Fin.val (h.inj _ _ a)
    simp only [plus] at b
    refine mod_cancel (c := o.val) (L := L) ?_ (Nat.mod_lt _ (by omega)) (by omega)
    rw [Nat.mod_add_mod, Nat.zero_add, Nat.mod_eq_of_lt L0, Nat.add_comm]; exact b.symm
  · intro j h0 hj z
    obtain ⟨⟨M, N, ne, hM, hN⟩, _⟩ := ht
    apply P63.twist_free ne hM hN (v o) h0 hj
    rw [iter_shift hs]
    congr 1
    apply Fin.ext
    simp only [plus]
    rw [Nat.add_mod, z, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt L0]

theorem fact_split (hm : 3 ≤ m) : ∃ a, fact (m+1) = m * (2*a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+3 := ⟨m-3, by omega⟩
  -- (n+4)(n+2) fact(n+1) is even: one of n+1, n+2 is
  have two : ∀ n, ∃ b, fact (n+2) = 2*b := by
    intro n
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨(n+3)*b, by rw [show n+1+2 = (n+2)+1 by omega, fact, hb, Nat.mul_left_comm]⟩
  obtain ⟨b, hb⟩ := two n
  refine ⟨(n+4)*b, ?_⟩
  rw [show n+3+1 = (n+2)+1+1 by omega, fact, fact, hb,
    Nat.mul_left_comm, Nat.mul_left_comm (n+2+1+1) 2 b]

/-- A shift of a cycle on (m+1)! vertices by the twist forces the parity of t. -/
theorem shift_parity (hm : 3 ≤ m) {t : Board m} (ht : Admissible t) {v : Fin L → Board m}
    (h : IsHamCycle v) (hL : L = fact (m+1)) (e : ShiftInvariant v (twist t)) :
    parity t = (m-1) % 2 := by
  obtain ⟨s, hs⟩ := e
  have ord := (shift_order (by omega) ht h hs).1
  obtain ⟨a, ha⟩ := fact_split hm
  rw [ha] at hL
  have se : s % 2 = 0 := by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero ord
    rw [hL, Nat.mul_assoc] at hc
    have := Nat.eq_of_mul_eq_mul_left (by omega) hc
    rw [this, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  have along (n : Nat) (i : Fin L) : parity (v (plus i n)) = (parity (v i) + n) % 2 := by
    induction n with
    | zero => rw [plus_zero]; have := parity_lt (v i); omega
    | succ n ih =>
      have := (h.adj (plus i n)).parity
      rw [succ_eq_plus, P63.plus_plus, ih] at this
      omega
  have o : Fin L := ⟨0, by have := h.long; omega⟩
  have p := congrArg parity (hs o)
  rw [along, parity_twist (by omega)] at p
  have := parity_lt t
  omega

/-- Everything in `Necessity`, given that the graph has (m+1)! vertices. -/
theorem necessity_of_count
    (count : ∀ m L, ∀ v : Fin L → Board m, IsHamCycle v → L = fact (m+1)) : Necessity := by
  intro m hm t ht L v h e
  have s := edge_shift (by omega) ht h e
  exact ⟨shift_parity (by omega) ht h (count m L v h) s, s, balanced_of_twist (by omega) ht h s⟩
#print axioms necessity_of_count
#print axioms shift_order
end P63.Q

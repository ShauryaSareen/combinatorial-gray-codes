import Final63
import Parity
import Relabel
namespace P63.Q
open Star
variable {k m : Nat}

def up (s : Slot k) : Slot (k+1) := some (toFin s)
theorem rank_up (s : Slot k) : rank (up s) = rank s + 1 := by cases s <;> simp [up, toFin, rank]
theorem up_inj {a b : Slot k} (h : up a = up b) : a = b := toFin_inj (Option.some.inj h)
theorem big_up (a : Board k) (s : Slot k) : (big a).atPos (up s) = up (a.atPos s) := big_some a s
theorem up_onto (i : Fin (k+1)) : ∃ s : Slot k, up s = some i := ⟨ofFin i, by simp [up]⟩

theorem inversions_big (a : Board k) : inversions (big a) = inversions a := by
  have h := countP_eq_of_mem (l := slotPairs (k+1))
    (p := fun p => decide (rank ((big a).atPos p.2) < rank ((big a).atPos p.1)))
    (k := ((slotPairs k).filter fun p => decide (rank (a.atPos p.2) < rank (a.atPos p.1))).map
      fun p => (up p.1, up p.2)) nodup_slotPairs ?_ ?_
  · unfold inversions
    rw [h, List.length_map, List.countP_eq_length_filter]
  · refine List.Pairwise.map _ ?_ (List.Pairwise.filter _ nodup_slotPairs)
    intro x y h e
    apply h
    exact Prod.ext (up_inj (Prod.mk.inj e).1) (up_inj (Prod.mk.inj e).2)
  · rintro ⟨x, y⟩
    simp only [List.mem_map, List.mem_filter, mem_slotPairs, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p, q⟩, ⟨h1, h2⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [big_up, rank_up] at *
      omega
    · rintro ⟨h1, h2⟩
      cases x with
      | none => rw [big_none] at h2; simp [rank] at h2
      | some i =>
        cases y with
        | none => simp [rank] at h1
        | some j =>
          obtain ⟨p, hp⟩ := up_onto i
          obtain ⟨q, hq⟩ := up_onto j
          rw [← hp, ← hq] at h1 h2 ⊢
          simp only [big_up, rank_up] at h1 h2
          exact ⟨(p, q), ⟨Nat.lt_of_add_lt_add_right h1, Nat.lt_of_add_lt_add_right h2⟩, rfl⟩
theorem parity_big (a : Board k) : parity (big a) = parity a := by
  unfold parity; rw [inversions_big]

/-- `g` preserves parity exactly when t has the parity of the cyclic shift. -/
theorem parity_g (hk : 0 < k) {t : Board k} (h : parity t = k % 2) (a : Board k) :
    parity (g t a) = parity a := by
  have e := congrArg parity (twist_big t a)
  rw [parity_twist (by omega), parity_big, parity_big, parity_big, h] at e
  have := parity_lt a
  omega
theorem parity_gz (hk : 0 < k) {t : Board k} (h : parity t = k % 2) (z : Int) (a : Board k) :
    parity (gz t z a) = parity a := by
  unfold gz
  generalize (z % ((k+1 : Nat) : Int)).toNat = n
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, parity_g hk h, ih]

/-- What the two-cycle construction must supply. -/
def QuotientCycle : Prop :=
  ∀ k, 5 ≤ k → ∀ t : Board k, Small t → parity t = k % 2 →
    ∃ l v, QCycle t l v ∧ (v = 1 ∨ v = -1)

/-- Sufficiency follows from the quotient cycles, for arbitrary fixed letters. -/
theorem sufficiency_of_quotient (H : QuotientCycle) : Sufficiency := by
  intro m hm T hT hp
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  refine sufficiency_of_fixed (none) (some 0) (by simp) ?_ T hT hp
  intro T h h0 o hp
  obtain ⟨t, ht, rfl⟩ := exists_small T h h0 o
  rw [parity_big] at hp
  obtain ⟨l, v, hq, hv⟩ := H k (by omega) t ht hp
  exact quotientLift k (by omega) t ht l v hq hv
#print axioms sufficiency_of_quotient
end P63.Q

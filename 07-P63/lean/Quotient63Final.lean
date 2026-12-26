import Necessity63
import Count
/-! Exported results of workstream 4 and the necessity half of Theorem 3. -/
namespace P63.Q
open Star
variable {k m L : Nat}

theorem mod_eq {a b m : Int} (h : (-a + b) % m = 0) : b % m = a % m := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
  rw [show b = a + m * c by omega, Int.add_mul_emod_self_left]

/-- Every small board is in the g-orbit of exactly one board with M in slot *, at exactly one
shift modulo m: the additional vertices are the g-orbits. -/
theorem orbit_normal {t : Board k} (h : Small t) (a : Board k) :
    ∃ b z, b.atPos none = none ∧ gz t z b = a ∧
      ∀ b' z', b'.atPos none = none → gz t z' b' = a →
        b' = b ∧ z' % ((k+1 : Nat):Int) = z % ((k+1 : Nat):Int) := by
  obtain ⟨q, z, e⟩ := rep_cover h (big a)
  cases q with
  | ord b =>
    have := spin_none' t z _ (by rw [e]; rfl)
    rw [rep_ord_none] at this; cases this
  | add b hb =>
    simp only [rep] at e
    rw [spin_big] at e
    refine ⟨b, z, hb, big_inj e, fun b' z' hb' e' => ?_⟩
    have e2 : spin t (-z + z') (rep (.add b' hb')) = rep (.add b hb) := by
      rw [← spin_add h]; simp only [rep]
      rw [spin_big, e', ← big_inj e, ← spin_big, spin_add h, spin_zero t _ (by
        rw [Int.add_left_neg]; simp)]
    obtain ⟨p, q⟩ := rep_unique h _ _ _ e2
    refine ⟨by injection p, mod_eq q⟩

/-- Two shifts give the same member of a g-orbit only if they agree modulo m. -/
theorem gz_inj {t : Board k} (h : Small t) (a : Board k) (z z' : Int) (e : gz t z a = gz t z' a) :
    z % ((k+1 : Nat):Int) = z' % ((k+1 : Nat):Int) := by
  obtain ⟨b, y, hb, e1, u⟩ := orbit_normal h a
  have ha : spin t (-y) (big a) = big b := by
    rw [← e1, ← spin_big, spin_add h, spin_zero t _ (by rw [Int.add_left_neg]; simp)]
  have e2 : spin t (-z' + z) (big a) = big a := by
    rw [← spin_add h, spin_big, e, ← spin_big, spin_add h,
      spin_zero t _ (by rw [Int.add_left_neg]; simp)]
  have := gz_free h (-z' + z) a (big_inj (by rw [← spin_big, e2]))
  exact mod_eq this

/-- The number of quotient vertices is n!/m. -/
theorem quotient_count (hk : 2 ≤ k) {t : Board k} (ht : Small t) {l v} (h : QCycle t l v)
    (hv : v = 1 ∨ v = -1) : (k+1) * l.length = fact (k+2) := by
  have : ∃ w : Fin ((k+1) * l.length) → Board (k+1),
      IsBalanced w ∧ ShiftInvariant w (twist (big t)) := by
    rcases hv with rfl | rfl
    · exact lift_unit hk ht h 1 (by simp)
    · exact lift_unit hk ht h k (by
        rw [show ((k:Nat):Int) * (-1) = 1 + ((k+1:Nat):Int) * (-1) by omega,
          Int.add_mul_emod_self_left])
  obtain ⟨w, hw, _⟩ := this
  exact hw.1.length_eq

/-- Theorem 3, necessity and balance; also valid for m = 3, 4, 5. -/
theorem necessity_general (hm : 3 ≤ m) {t : Board m} (ht : Admissible t) {v : Fin L → Board m}
    (h : IsHamCycle v) (e : EdgeInvariant v (twist t)) :
    parity t = (m-1) % 2 ∧ ShiftInvariant v (twist t) ∧ IsBalanced v :=
  have s := edge_shift hm ht h e
  ⟨shift_parity hm ht h h.length_eq s, s, balanced_of_twist (by omega) ht h s⟩

theorem necessity : Necessity := fun _ hm _ ht _ _ h e => necessity_general (by omega) ht h e

/-- The induced cycle automorphism: a rotation by s, of order exactly m = n-1. -/
theorem induced_rotation (hm : 3 ≤ m) {t : Board m} (ht : Admissible t) {v : Fin L → Board m}
    (h : IsHamCycle v) (e : EdgeInvariant v (twist t)) :
    ∃ s, (∀ i, twist t (v i) = v (plus i s)) ∧ (m*s) % L = 0 ∧
      ∀ j, 0 < j → j < m → (j*s) % L ≠ 0 := by
  obtain ⟨s, hs⟩ := edge_shift hm ht h e
  exact ⟨s, hs, shift_order (by omega) ht h hs⟩
#print axioms necessity
#print axioms induced_rotation
#print axioms orbit_normal
#print axioms gz_inj
#print axioms quotient_count
#print axioms quotientLift
#print axioms sufficiency_of_quotient
#print axioms step_edge
#print axioms edge_step
end P63.Q

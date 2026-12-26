import Parity

/-! Relabeling all letters by one bijection `q`. It carries Hamilton cycles for the twist `t`
to Hamilton cycles for the conjugate twist, so the two fixed letters may be chosen freely. -/
namespace P63
open Star
variable {m L : Nat}

theorem mul_edge {q x y : Board m} {i : Fin m} (h : Edge x y i) : Edge (mul q x) (mul q y) i := by
  intro a; simp [h a]

theorem IsHamCycle.relabel {v : Fin L → Board m} (h : IsHamCycle v) (q : Board m) :
    IsHamCycle fun i => mul q (v i) where
  long := h.long
  inj i j e := h.inj i j (mul_left_cancel e)
  onto x := by
    obtain ⟨i, hi⟩ := h.onto (mul (inv q) x)
    exact ⟨i, by simp [hi]⟩
  adj i := (h.adj i).imp fun _ => mul_edge

theorem IsBalanced.relabel {v : Fin L → Board m} (h : IsBalanced v) (q : Board m) :
    IsBalanced fun i => mul q (v i) := by
  obtain ⟨h, c, hc, e⟩ := h
  exact ⟨h.relabel q, c, fun i => mul_edge (hc i), e⟩

noncomputable def conj (q t : Board m) : Board m := mul q (mul t (inv q))

theorem conj_twist (q t x : Board m) : twist (conj q t) (mul q x) = mul q (twist t x) := by
  simp [conj, twist, move, mul_assoc]

theorem conj_pow (q t : Board m) (k : Nat) : pow (conj q t) k = conj q (pow t k) := by
  induction k with
  | zero => simp [pow, conj]
  | succ k ih => rw [pow_succ, ih]; simp [conj, pow_succ, mul_assoc]

theorem ShiftInvariant.relabel {v : Fin L → Board m} {t : Board m}
    (h : ShiftInvariant v (twist t)) (q : Board m) :
    ShiftInvariant (fun i => mul q (v i)) (twist (conj q t)) := by
  obtain ⟨s, h⟩ := h
  exact ⟨s, fun i => by rw [conj_twist, h]⟩

/-- For sufficiency it is enough to treat letter permutations fixing two chosen letters. -/
theorem sufficiency_of_fixed (M N : Slot m) (ne : M ≠ N)
    (h : ∀ t : Board m, t.atPos M = M → t.atPos N = N → pow t m = one m →
      parity t = (m - 1) % 2 →
      ∃ L, ∃ v : Fin L → Board m, IsBalanced v ∧ ShiftInvariant v (twist t))
    (t : Board m) (ht : Admissible t) (hp : parity t = (m - 1) % 2) :
    ∃ L, ∃ v : Fin L → Board m, IsBalanced v ∧ ShiftInvariant v (twist t) := by
  obtain ⟨⟨A, B, neAB, hA, hB⟩, hpow⟩ := ht
  obtain ⟨q, qM, qN⟩ := exists_two ne neAB
  have iA : (inv q).atPos A = M := by rw [← qM, inv_apply]
  have iB : (inv q).atPos B = N := by rw [← qN, inv_apply]
  obtain ⟨L, v, hv, hs⟩ := h (conj (inv q) t)
    (by simp [conj, qM, hA, iA]) (by simp [conj, qN, hB, iB])
    (by rw [conj_pow, hpow]; simp [conj])
    (by rw [conj, parity_conj, hp])
  refine ⟨L, _, hv.relabel q, ?_⟩
  have := hs.relabel q
  rwa [show conj q (conj (inv q) t) = t by simp [conj, mul_assoc]] at this

theorem pow_even {t : Board m} (h : pow t 2 = one m) {k : Nat} (hk : k % 2 = 0) :
    pow t k = one m := by
  rw [show k = 2 * (k / 2) by omega, pow_mul, h, one_pow]

/-- Admissible twists of the right parity exist from `m = 4` on (`n = 5`). -/
theorem exists_admissible (hm : 4 ≤ m) :
    ∃ t : Board m, Admissible t ∧ parity t = (m - 1) % 2 := by
  by_cases h : m % 2 = 1
  · exact ⟨one m, ⟨⟨none, some ⟨0, by omega⟩, by simp, rfl, rfl⟩, one_pow m⟩, by
      rw [parity_one]; omega⟩
  · have ne : (some ⟨1, by omega⟩ : Slot m) ≠ some ⟨2, by omega⟩ := by simp
    refine ⟨exch (some ⟨1, by omega⟩) (some ⟨2, by omega⟩),
      ⟨⟨none, some ⟨0, by omega⟩, by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact exch_other (by simp) (by simp)
    · exact exch_other (by simp) (by simp)
    · have two : pow (exch (some ⟨1, by omega⟩) (some ⟨2, by omega⟩)) 2 = one m := by
        apply Board.ext
        intro s
        simp only [pow, mul_apply, one_apply]
        by_cases h1 : s = some ⟨1, by omega⟩
        · simp [h1]
        by_cases h2 : s = some ⟨2, by omega⟩
        · simp [h2]
        rw [exch_other h1 h2, exch_other h1 h2]
      exact pow_even two (by omega)
    · rw [parity_exch ne]; omega

end P63

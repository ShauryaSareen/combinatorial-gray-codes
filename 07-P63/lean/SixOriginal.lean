import Final
namespace P63.Original
open Star P63

def PrescribedAnswerSix : Prop :=
  ∀ n, 6 ≤ n → ∀ t : Fin n → Fin n, Bijective t →
    (∃ M N, M ≠ N ∧ t M = M ∧ t N = N) → (∀ x, iter t (n - 1) x = x) →
    ((∃ L, ∃ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
        CyclicListing w c ∧ Invariant t w) ↔ sgn t = (-1) ^ (n - 2)) ∧
    ∀ L, ∀ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
      CyclicListing w c → Invariant t w → EquallyOften c

theorem prescribedAnswerSix : PrescribedAnswerSix := by
  intro n hn t ht hfix hpow
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨T, rfl⟩ : ∃ T : Board m, enc T = t := ⟨dec t ht, enc_dec _ _⟩
  have adm : Admissible T := by
    refine ⟨?_, ?_⟩
    · obtain ⟨M, N, ne, h1, h2⟩ := hfix
      refine ⟨slot M, slot N, fun e => ne (slot_inj e), pos_inj ?_, pos_inj ?_⟩
      · rw [← enc_pos, pos_slot, h1]
      · rw [← enc_pos, pos_slot, h2]
    · apply Board.ext
      intro a
      apply pos_inj
      rw [← enc_iter]
      exact hpow _
  refine ⟨?_, ?_⟩
  · rw [sgn_enc]
    refine Iff.trans ?_ (P63.prescribedSymmetry_six (m + 1) hn T adm).1
    constructor
    · rintro ⟨L, w, c, hl, hi⟩
      obtain ⟨v, d, hv, _, hw, _⟩ := cycle_of_listing hl
      obtain rfl := funext hw
      exact ⟨L, v, hv, (invariant_iff _ _).1 hi⟩
    · rintro ⟨L, v, hv, hi⟩
      exact ⟨L, _, _, listing_of_cycle hv (fun i => Classical.choose_spec (hv.adj i)),
        (invariant_iff _ _).2 hi⟩
  · intro L w c hl hi
    obtain ⟨v, d, hv, hd, hw, hc⟩ := cycle_of_listing hl
    obtain rfl := funext hw
    obtain rfl := funext hc
    obtain ⟨_, d', hd', e⟩ := (P63.prescribedSymmetry_six (m + 1) hn T adm).2 L v hv ((invariant_iff _ _).1 hi)
    have : d = d' := funext fun i => Edge.unique (hd i) (hd' i)
    subst this
    intro a b ha hb
    obtain ⟨a', ha'⟩ := slot_some ha
    obtain ⟨b', hb'⟩ := slot_some hb
    rw [← pos_slot a, ← pos_slot b, ha', hb', frequency_eq, frequency_eq]
    exact e _ _

#print axioms prescribedAnswerSix
end P63.Original

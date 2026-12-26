import Original

/-! # The symmetry statements in original terms -/
namespace P63.Original
open Star P63

/-- Leaf positions `1, ..., n-1` move one step forward cyclically; the center stays. -/
def forward {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val = 0 then i else ⟨i.val % (n - 1) + 1, by
    have := i.isLt
    have := Nat.mod_lt i.val (show 0 < n - 1 by omega)
    omega⟩

/-- `y` is `x` with the leaves moved one step forward and every letter replaced by its
image under `t`. -/
def Rotated {n : Nat} (t x y : Fin n → Fin n) : Prop := ∀ i, y (forward i) = t (x i)

/-- The cyclic listing is invariant: every step is carried to a step, in either direction. -/
def Invariant {n L : Nat} (t : Fin n → Fin n) (w : Fin L → Fin n → Fin n) : Prop :=
  ∀ i, ∃ j, (Rotated t (w i) (w j) ∧ Rotated t (w (succ i)) (w (succ j))) ∨
            (Rotated t (w i) (w (succ j)) ∧ Rotated t (w (succ i)) (w j))

def inversions {n : Nat} (t : Fin n → Fin n) : Nat :=
  (((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)).filter
    fun p => decide (p.1.val < p.2.val)).countP fun p => decide ((t p.2).val < (t p.1).val)

/-- Sign of a permutation, by counting inversions. -/
def sgn {n : Nat} (t : Fin n → Fin n) : Int := if inversions t % 2 = 0 then 1 else -1

/-- Theorem 3 of the manuscript. -/
def PrescribedAnswer : Prop :=
  ∀ n, 7 ≤ n → ∀ t : Fin n → Fin n, Bijective t →
    (∃ M N, M ≠ N ∧ t M = M ∧ t N = N) → (∀ x, iter t (n - 1) x = x) →
    ((∃ L, ∃ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
        CyclicListing w c ∧ Invariant t w) ↔ sgn t = (-1) ^ (n - 2)) ∧
    ∀ L, ∀ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
      CyclicListing w c → Invariant t w → EquallyOften c

/-- The symmetric part of Theorem 1. The listing is balanced, and one position permutation
`σ` fixing the center together with one letter permutation `τ` shifts it by `s` places.
`σ` is transitive on the leaves and the shift has order exactly `n - 1`. -/
def SymmetricAnswer : Prop :=
  ∀ n, 5 ≤ n → ∃ L, ∃ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n) (σ τ : Fin n → Fin n)
    (s : Nat), CyclicListing w c ∧ EquallyOften c ∧ Bijective σ ∧ Bijective τ ∧
      (∀ z, z.val = 0 → σ z = z) ∧
      (∀ a b, a.val ≠ 0 → b.val ≠ 0 → ∃ j, iter σ j a = b) ∧
      (∀ i p, w (plus i s) (σ p) = τ (w i p)) ∧
      (n - 1) * s % L = 0 ∧ ∀ j, 0 < j → j < n - 1 → j * s % L ≠ 0

/-! ## Translation -/
variable {m L : Nat}

theorem enc_pos (x : Board m) (a : Slot m) : enc x (pos a) = pos (x.atPos a) := by simp [enc]

theorem forward_pos (a : Slot m) : forward (pos a) = pos ((turn m).atPos a) := by
  cases a with
  | none => simp [forward, pos_none]
  | some i =>
    have h : (pos (some i)).val ≠ 0 := Nat.succ_ne_zero _
    rw [forward, dif_neg h]
    exact Fin.ext rfl

theorem rotated_iff (t x y : Board m) : Rotated (enc t) (enc x) (enc y) ↔ twist t x = y := by
  constructor
  · intro h
    apply Board.ext
    intro b
    obtain ⟨a, rfl⟩ := (turn m).onto b
    have := h (pos a)
    rw [forward_pos, enc_pos, enc_pos, enc_pos] at this
    rw [twist, move_apply]
    exact (pos_inj this).symm
  · rintro rfl i
    rw [← pos_slot i, forward_pos, enc_pos, enc_pos, enc_pos, twist, move_apply]

theorem enc_iter (t : Board m) (k : Nat) (a : Slot m) :
    iter (enc t) k (pos a) = pos ((pow t k).atPos a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, enc_pos]; rfl

theorem inversions_enc (t : Board m) : inversions (enc t) = P63.inversions t := by
  have p : ((slotPairs m).map fun q => (pos q.1, pos q.2)).Perm
      (((List.finRange (m+1)).flatMap fun a => (List.finRange (m+1)).map fun b => (a, b)).filter
        fun p => decide (p.1.val < p.2.val)) := by
    apply perm_of_nodup
    · exact List.Pairwise.map _ (fun a b h e => h (Prod.ext (pos_inj (Prod.mk.inj e).1)
        (pos_inj (Prod.mk.inj e).2))) nodup_slotPairs
    · apply List.Pairwise.filter
      rw [List.pairwise_flatMap]
      refine ⟨fun a _ => List.Pairwise.map _ (fun b c h e => h (Prod.mk.inj e).2)
        (nodup_finRange _), ?_⟩
      refine List.Pairwise.imp ?_ (nodup_finRange (m+1))
      intro a b h x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact h (Prod.mk.inj e).1
    · rintro ⟨a, b⟩
      simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨q, hq, e⟩
        rw [mem_slotPairs] at hq
        cases e
        exact ⟨⟨_, _, rfl⟩, hq⟩
      · rintro ⟨_, h⟩
        refine ⟨(slot a, slot b), ?_, by simp⟩
        rw [mem_slotPairs]
        have h1 := congrArg Fin.val (pos_slot a)
        have h2 := congrArg Fin.val (pos_slot b)
        simp only [pos] at h1 h2
        dsimp only at h ⊢
        omega
  have h := p.countP_eq (fun p => decide ((enc t p.2).val < (enc t p.1).val))
  rw [List.countP_map] at h
  unfold inversions
  rw [← h]
  apply List.countP_congr
  intro q _
  simp only [Function.comp, enc_pos]
  exact Iff.rfl

theorem sgn_enc (t : Board m) : sgn (enc t) = sign t := by
  unfold sgn sign parity; rw [inversions_enc]

theorem invariant_iff (t : Board m) (v : Fin L → Board m) :
    Invariant (enc t) (fun i => enc (v i)) ↔ EdgeInvariant v (twist t) := by
  unfold Invariant EdgeInvariant
  simp only [rotated_iff]

theorem prescribedAnswer_of (h : PrescribedSymmetry) (k : InvariantBalanced) :
    PrescribedAnswer := by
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
    refine Iff.trans ?_ (h (m + 1) hn T adm)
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
    obtain ⟨_, d', hd', e⟩ := k (m + 1) hn T adm L v hv ((invariant_iff _ _).1 hi)
    have : d = d' := funext fun i => Edge.unique (hd i) (hd' i)
    subst this
    intro a b ha hb
    obtain ⟨a', ha'⟩ := slot_some ha
    obtain ⟨b', hb'⟩ := slot_some hb
    rw [← pos_slot a, ← pos_slot b, ha', hb', frequency_eq, frequency_eq]
    exact e _ _

theorem iter_shift {v : Fin L → Board m} {F : Board m → Board m} {s : Nat}
    (h : ∀ i, F (v i) = v (plus i s)) (j : Nat) (i : Fin L) :
    iter F j (v i) = v (plus i (j * s)) := by
  induction j with
  | zero => simp [iter, plus, Nat.mod_eq_of_lt i.isLt]
  | succ j ih => rw [iter, ih, h, plus_plus, Nat.succ_mul]

theorem plus_eq_self {i : Fin L} {s : Nat} : plus i s = i ↔ s % L = 0 := by
  have hi := i.isLt
  have hs := Nat.mod_lt s (show 0 < L by omega)
  rw [Fin.ext_iff, plus_val]
  split <;> omega

theorem symmetricAnswer_of (h : SymmetricExistence) : SymmetricAnswer := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L, v, hb, p, t, hp, trans, ⟨_, ho, hmin⟩, s, hs⟩ := h (m + 1) hn
  obtain ⟨c, hc, e⟩ := hb.2
  have hL : 0 < L := by have := hb.1.long; omega
  refine ⟨L, _, _, enc p, enc t, s, listing_of_cycle hb.1 hc, ?_, enc_bij _, enc_bij _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨a', ha'⟩ := slot_some ha
    obtain ⟨b', hb'⟩ := slot_some hb
    rw [← pos_slot a, ← pos_slot b, ha', hb', frequency_eq, frequency_eq]
    exact e _ _
  · intro z hz
    rw [← pos_slot z, enc_pos, slot_zero hz, hp]
  · intro a b ha hb
    obtain ⟨a', ha'⟩ := slot_some ha
    obtain ⟨b', hb'⟩ := slot_some hb
    obtain ⟨j, hj⟩ := trans a' b'
    exact ⟨j, by rw [← pos_slot a, ← pos_slot b, ha', hb', enc_iter]; exact congrArg pos hj⟩
  · intro i q
    show enc (v (plus i s)) (enc p q) = enc t (enc (v i) q)
    rw [← pos_slot q, enc_pos, enc_pos, enc_pos, enc_pos, ← hs, move_apply]
  · have := ho (v ⟨0, hL⟩)
    rw [iter_shift hs] at this
    exact plus_eq_self.1 (hb.1.inj _ _ this)
  · intro j h0 hj hz
    obtain ⟨x, hx⟩ := hmin j h0 hj
    obtain ⟨i, rfl⟩ := hb.1.onto x
    apply hx
    rw [iter_shift hs, plus_eq_self.2 hz]

end P63.Original

import Count

/-! # The question in its original terms
Arrangements of `n` letters are bijections `Fin n → Fin n` (position to letter), position `0`
is the center, and a step exchanges the entry at `0` with the entry at some other position.
This file uses none of the board definitions in its statements and proves them equivalent. -/
namespace P63.Original
open Star P63

def Bijective {n : Nat} (x : Fin n → Fin n) : Prop :=
  (∀ a b, x a = x b → a = b) ∧ ∀ b, ∃ a, x a = b

/-- `y` arises from `x` by exchanging the entries at positions `0` and `i ≠ 0`. -/
def StarStep {n : Nat} (x y : Fin n → Fin n) (i : Fin n) : Prop :=
  i.val ≠ 0 ∧ ∀ z : Fin n, z.val = 0 →
    y z = x i ∧ y i = x z ∧ ∀ k, k ≠ z → k ≠ i → y k = x k

/-- A cyclic listing `w 0, ..., w (L-1)` of all arrangements, each exactly once, in which
step `i` (from `w i` to the next one, and from the last back to the first) exchanges the
center with position `c i`. -/
structure CyclicListing {n L : Nat} (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n) : Prop where
  long : 3 ≤ L
  bijective : ∀ i, Bijective (w i)
  distinct : ∀ i j, w i = w j → i = j
  complete : ∀ x, Bijective x → ∃ i, w i = x
  step : ∀ i, StarStep (w i) (w (succ i)) (c i)

/-- Number of steps, closing step included, that use position `a`. -/
def frequency {n L : Nat} (c : Fin L → Fin n) (a : Fin n) : Nat :=
  (List.finRange L).countP fun i => decide (c i = a)

def EquallyOften {n L : Nat} (c : Fin L → Fin n) : Prop :=
  ∀ a b : Fin n, a.val ≠ 0 → b.val ≠ 0 → frequency c a = frequency c b

/-- The answer to Q8 of Gregor, Merino and Mütze, P63 of Mütze's survey. -/
def Answer : Prop :=
  ∀ n, 3 ≤ n → ((∃ L, ∃ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
    CyclicListing w c ∧ EquallyOften c) ↔ n ≠ 4)

/-- The same with the exact frequency. -/
def AnswerExact : Prop :=
  ∀ n, 3 ≤ n → ((∃ (w : Fin (fact n) → Fin n → Fin n) (c : Fin (fact n) → Fin n),
    CyclicListing w c ∧ ∀ a : Fin n, a.val ≠ 0 → frequency c a = n * fact (n - 2)) ↔ n ≠ 4)

/-! ## Translation -/
variable {m L : Nat}

def pos (a : Slot m) : Fin (m + 1) := ⟨rank a, rank_lt a⟩
def slot (i : Fin (m + 1)) : Slot m := (slots m)[i.val]'(by rw [slots_length]; exact i.isLt)
@[simp] theorem slot_pos (a : Slot m) : slot (pos a) = a := slots_get a _
@[simp] theorem pos_slot (i : Fin (m + 1)) : pos (slot i) = i := Fin.ext (rank_slots _ _)
theorem pos_inj {a b : Slot m} (h : pos a = pos b) : a = b := by
  rw [← slot_pos a, h, slot_pos]
theorem slot_inj {a b : Fin (m + 1)} (h : slot a = slot b) : a = b := by
  rw [← pos_slot a, h, pos_slot]
theorem pos_none : (pos (none : Slot m)).val = 0 := rfl
theorem slot_zero {z : Fin (m + 1)} (h : z.val = 0) : slot z = none := by
  apply pos_inj; rw [pos_slot]; exact Fin.ext h
theorem slot_some {i : Fin (m + 1)} (h : i.val ≠ 0) : ∃ k, slot i = some k := by
  cases e : slot i with
  | none => rw [← pos_slot i, e] at h; exact absurd rfl h
  | some k => exact ⟨k, rfl⟩

/-- The arrangement described by a board. -/
def enc (x : Board m) : Fin (m + 1) → Fin (m + 1) := fun i => pos (x.atPos (slot i))

theorem enc_bij (x : Board m) : Bijective (enc x) :=
  ⟨fun _ _ h => slot_inj (x.inj _ _ (pos_inj h)), fun b => by
    obtain ⟨a, h⟩ := x.onto (slot b)
    exact ⟨pos a, by simp [enc, h]⟩⟩

def dec (y : Fin (m + 1) → Fin (m + 1)) (h : Bijective y) : Board m :=
  ⟨fun a => slot (y (pos a)), fun _ _ e => pos_inj (h.1 _ _ (slot_inj e)), fun b => by
    obtain ⟨a, e⟩ := h.2 (pos b)
    exact ⟨slot a, by simp [e]⟩⟩

@[simp] theorem enc_dec (y : Fin (m + 1) → Fin (m + 1)) (h : Bijective y) : enc (dec y h) = y := by
  funext i; simp [enc, dec]
theorem enc_inj {x y : Board m} (h : enc x = enc y) : x = y := by
  apply Board.ext
  intro a
  have := congrFun h (pos a)
  simp only [enc, slot_pos] at this
  exact pos_inj this

/-- Star steps of arrangements are exactly the colored edges of the board graph. -/
theorem step_iff (x y : Board m) (i : Fin m) :
    StarStep (enc x) (enc y) (pos (some i)) ↔ Edge x y i := by
  constructor
  · rintro ⟨_, h⟩ a
    obtain ⟨h1, h2, h3⟩ := h (pos none) pos_none
    simp only [enc, slot_pos] at h1 h2 h3
    cases a with
    | none => exact pos_inj h2
    | some k =>
      by_cases e : k = i
      · subst e; rw [swap_self]; exact pos_inj h1
      · rw [swap_other e]
        have := h3 (pos (some k)) (fun h => by simpa using pos_inj h)
          (fun h => e (Option.some.inj (pos_inj h)))
        rw [slot_pos] at this
        exact pos_inj this
  · intro h
    refine ⟨Nat.succ_ne_zero _, fun z hz => ?_⟩
    have hz := slot_zero hz
    refine ⟨?_, ?_, fun k h1 h2 => ?_⟩
    · simp only [enc, slot_pos, hz]
      have := h (some i)
      rw [swap_self] at this; rw [this]
    · simp only [enc, slot_pos, hz]
      have := h none
      rw [swap_none] at this; rw [this]
    · simp only [enc]
      cases e : slot k with
      | none => exact absurd (slot_inj (e.trans hz.symm)) h1
      | some j =>
        have ne : j ≠ i := by rintro rfl; exact h2 (by rw [← pos_slot k, e])
        have := h (some j)
        rw [swap_other ne] at this; rw [this]

theorem listing_of_cycle {v : Fin L → Board m} {c : Fin L → Fin m} (h : IsHamCycle v)
    (hc : Colors v c) : CyclicListing (fun i => enc (v i)) (fun i => pos (some (c i))) where
  long := h.long
  bijective _ := enc_bij _
  distinct i j e := h.inj i j (enc_inj e)
  complete x hx := by
    obtain ⟨i, hi⟩ := h.onto (dec x hx)
    exact ⟨i, by rw [hi, enc_dec]⟩
  step i := (step_iff _ _ _).2 (hc i)

theorem cycle_of_listing {w : Fin L → Fin (m + 1) → Fin (m + 1)} {c : Fin L → Fin (m + 1)}
    (h : CyclicListing w c) : ∃ (v : Fin L → Board m) (d : Fin L → Fin m),
      IsHamCycle v ∧ Colors v d ∧ (∀ i, w i = enc (v i)) ∧ ∀ i, c i = pos (some (d i)) := by
  have hd : ∀ i, ∃ k, slot (c i) = some k := fun i => slot_some (h.step i).1
  let v : Fin L → Board m := fun i => dec (w i) (h.bijective i)
  let d : Fin L → Fin m := fun i => Classical.choose (hd i)
  have hv : ∀ i, w i = enc (v i) := fun i => (enc_dec _ _).symm
  have hdc : ∀ i, c i = pos (some (d i)) := fun i => by
    rw [← Classical.choose_spec (hd i), pos_slot]
  have col : Colors v d := fun i => by
    rw [← step_iff, ← hv, ← hv, ← hdc]; exact h.step i
  refine ⟨v, d, ⟨h.long, fun i j e => h.distinct i j (by rw [hv, hv, e]), fun x => ?_,
    fun i => ⟨d i, col i⟩⟩, col, hv, hdc⟩
  obtain ⟨i, hi⟩ := h.complete (enc x) (enc_bij x)
  exact ⟨i, enc_inj (by rw [← hv, hi])⟩

theorem frequency_eq (d : Fin L → Fin m) (a : Fin m) :
    frequency (fun i => pos (some (d i))) (pos (some a)) = uses d a := by
  apply List.countP_congr
  intro i _
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Option.some.inj (pos_inj h), fun h => by rw [h]⟩

theorem balanced_iff : (∃ v : Fin L → Board m, IsBalanced v) ↔
    ∃ (w : Fin L → Fin (m + 1) → Fin (m + 1)) (c : Fin L → Fin (m + 1)),
      CyclicListing w c ∧ EquallyOften c := by
  constructor
  · rintro ⟨v, h, c, hc, e⟩
    refine ⟨_, _, listing_of_cycle h hc, fun a b ha hb => ?_⟩
    obtain ⟨a', ha'⟩ := slot_some ha
    obtain ⟨b', hb'⟩ := slot_some hb
    rw [← pos_slot a, ← pos_slot b, ha', hb', frequency_eq, frequency_eq]
    exact e _ _
  · rintro ⟨w, c, h, e⟩
    obtain ⟨v, d, hv, hd, _, hc⟩ := cycle_of_listing h
    refine ⟨v, hv, d, hd, fun a b => ?_⟩
    rw [← frequency_eq, ← frequency_eq, ← funext hc]
    exact e _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)

/-- The internal classification is the original question. -/
theorem answer_iff : Classification ↔ Answer := by
  unfold Classification Answer
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← exists_congr fun L => balanced_iff (m := m) (L := L)]
  exact Iff.rfl

theorem answerExact_of (h : Classification) : AnswerExact := by
  intro n hn
  rw [← h n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rintro ⟨w, c, hl, e⟩
    exact ⟨_, balanced_iff.2 ⟨w, c, hl, fun a b ha hb => (e a ha).trans (e b hb).symm⟩⟩
  · rintro ⟨L, v, hv⟩
    have hL : L = fact (m + 1) := hv.1.length_eq
    subst hL
    obtain ⟨c, hc, _⟩ := hv.2
    refine ⟨_, _, listing_of_cycle hv.1 hc, fun a ha => ?_⟩
    obtain ⟨a', ha'⟩ := slot_some ha
    rw [← pos_slot a, ha', frequency_eq]
    exact exactFrequency (m + 1) hn _ v hv c hc a'

end P63.Original

import Bridge

/-! There are `(m+1)!` boards, so every Hamilton cycle has that length, and in a balanced
one each leaf is used exactly `(m+1) (m-1)!` times, closing step included. -/
namespace P63
open Star
variable {m L : Nat}

theorem slots_length : (slots m).length = m + 1 := by simp [slots]

theorem countP_mem {l : List (Slot m)} (h : l.Nodup) :
    (slots m).countP (fun a => decide (a ∈ l)) = l.length :=
  countP_eq_of_mem nodup_slots h (by simp [mem_slots])

theorem countP_notMem {l : List (Slot m)} (h : l.Nodup) :
    (slots m).countP (fun a => decide (a ∉ l)) = m + 1 - l.length := by
  have e := List.length_eq_countP_add_countP (l := slots m) (fun a => decide (a ∈ l))
  rw [slots_length, countP_mem h] at e
  simp only [decide_eq_true_eq] at e
  omega

theorem mem_of_full {l : List (Slot m)} (h : l.Nodup) (hl : l.length = m + 1) (b : Slot m) :
    b ∈ l := by
  have e := countP_notMem h
  rw [hl, Nat.sub_self, List.countP_eq_zero] at e
  simpa using e b (mem_slots b)

/-- Repetition-free words of length `k`. -/
def words (m : Nat) : Nat → List (List (Slot m))
  | 0 => [[]]
  | k + 1 => (words m k).flatMap fun l => ((slots m).filter fun a => decide (a ∉ l)).map (· :: l)

theorem mem_words (k : Nat) (l : List (Slot m)) : l ∈ words m k ↔ l.Nodup ∧ l.length = k := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, a, ⟨_, ha⟩, rfl⟩
      rw [ih] at hw
      exact ⟨List.nodup_cons.2 ⟨ha, hw.1⟩, by simp [hw.2]⟩
    · rintro ⟨h, hl⟩
      cases l with
      | nil => simp at hl
      | cons a w =>
        rw [List.nodup_cons] at h
        exact ⟨w, (ih w).2 ⟨h.2, by simpa using hl⟩, a, ⟨mem_slots a, h.1⟩, rfl⟩

theorem nodup_words (k : Nat) : (words m k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun l _ => List.Pairwise.map _ (fun a b h e => h (List.cons.inj e).1)
      (List.Pairwise.filter _ nodup_slots), List.Pairwise.imp ?_ ih⟩
    intro l w h x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact h (List.cons.inj e).2

theorem length_words (k : Nat) (hk : k ≤ m + 1) :
    (words m k).length * fact (m + 1 - k) = fact (m + 1) := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have e : (words m (k+1)).length = (words m k).length * (m + 1 - k) := by
      rw [words, List.length_flatMap]
      have : ∀ ls : List (List (Slot m)), (∀ l ∈ ls, l.Nodup ∧ l.length = k) →
          (ls.map fun l => (((slots m).filter fun a => decide (a ∉ l)).map (· :: l)).length).sum
            = ls.length * (m + 1 - k) := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls ihl =>
          intro h
          have hl := h l List.mem_cons_self
          rw [List.map_cons, List.sum_cons, ihl fun w hw => h w (List.mem_cons_of_mem _ hw),
            List.length_map, ← List.countP_eq_length_filter, countP_notMem hl.1, hl.2,
            List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact this _ fun l hl => (mem_words k l).1 hl
    rw [e, Nat.mul_assoc]
    have f : (m + 1 - k) * fact (m + 1 - (k + 1)) = fact (m + 1 - k) := by
      rw [show m + 1 - k = (m + 1 - (k + 1)) + 1 by omega]; rfl
    rw [f]
    exact ih (by omega)

/-- A board as the word of its letters, center first. -/
def toWord (x : Board m) : List (Slot m) := (slots m).map x.atPos

theorem toWord_inj {x y : Board m} (h : toWord x = toWord y) : x = y :=
  Board.ext fun a => List.map_inj_left.1 h a (mem_slots a)

theorem toWord_mem (x : Board m) : toWord x ∈ words m (m + 1) := by
  rw [mem_words]
  exact ⟨List.Pairwise.map _ (fun a b h e => h (x.inj _ _ e)) nodup_slots, by
    simp [toWord, slots_length]⟩

theorem slots_get (a : Slot m) (h : rank a < (slots m).length) : (slots m)[rank a] = a := by
  cases a with
  | none => rfl
  | some i => simp [slots, rank]

theorem rank_lt (a : Slot m) : rank a < m + 1 := by
  cases a with
  | none => simp [rank]
  | some i => have := i.isLt; simp only [rank]; omega

theorem rank_slots (i : Nat) (h : i < (slots m).length) : rank (slots m)[i] = i := by
  cases i with
  | zero => rfl
  | succ i => simp [slots, rank]

theorem toWord_onto {l : List (Slot m)} (h : l ∈ words m (m + 1)) : ∃ x : Board m, toWord x = l := by
  rw [mem_words] at h
  obtain ⟨hn, hl⟩ := h
  refine ⟨⟨fun a => l[rank a]'(by rw [hl]; exact rank_lt a), ?_, ?_⟩, ?_⟩
  · intro a b e
    have ha : rank a < l.length := by rw [hl]; exact rank_lt a
    have hb : rank b < l.length := by rw [hl]; exact rank_lt b
    have pw := List.pairwise_iff_getElem.1 hn
    apply rank_inj
    rcases Nat.lt_trichotomy (rank a) (rank b) with c | c | c
    · exact absurd e (pw _ _ ha hb c)
    · exact c
    · exact absurd e.symm (pw _ _ hb ha c)
  · intro b
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_of_full hn hl b)
    have hs : i < (slots m).length := by rw [slots_length]; omega
    refine ⟨(slots m)[i], ?_⟩
    simp only [rank_slots]
    exact e
  · apply List.ext_getElem
    · simp [toWord, slots_length, hl]
    · intro i h1 h2
      simp only [toWord, List.getElem_map, rank_slots]

/-- A repetition-free enumeration of all boards has `(m+1)!` terms. -/
theorem length_of_enumeration {v : Fin L → Board m} (inj : ∀ i j, v i = v j → i = j)
    (onto : ∀ x, ∃ i, v i = x) : L = fact (m + 1) := by
  have p : ((List.finRange L).map fun i => toWord (v i)).Perm (words m (m + 1)) := by
    apply perm_of_nodup _ (nodup_words _)
    · intro l
      simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact toWord_mem _
      · intro h
        obtain ⟨x, rfl⟩ := toWord_onto h
        obtain ⟨i, rfl⟩ := onto x
        exact ⟨i, rfl⟩
    · exact List.Pairwise.map _ (fun a b h e => h (inj _ _ (toWord_inj e))) (nodup_finRange L)
  have e := length_words (m := m) (m + 1) (Nat.le_refl _)
  rw [← p.length_eq] at e
  simpa [fact] using e

theorem IsHamCycle.length_eq {v : Fin L → Board m} (h : IsHamCycle v) : L = fact (m + 1) :=
  length_of_enumeration h.inj h.onto

theorem sum_uses (c : Fin L → Fin m) (l : List (Fin L)) :
    ((List.finRange m).map fun a => l.countP fun i => decide (c i = a)).sum = l.length := by
  induction l with
  | nil =>
    have : ∀ k : List (Fin m), (k.map fun _ => 0).sum = 0 := by
      intro k; induction k <;> simp_all
    simpa using this _
  | cons i l ih =>
    have add : ∀ (k : List (Fin m)) (f : Fin m → Nat) (p : Fin m → Bool),
        (k.map fun a => f a + if p a then 1 else 0).sum = (k.map f).sum + k.countP p := by
      intro k f p
      induction k with
      | nil => rfl
      | cons a k ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.countP_cons]; omega
    simp only [List.countP_cons]
    rw [add, ih, List.length_cons]
    congr 1
    exact countP_eq_of_mem (k := [c i]) (nodup_finRange m) (by simp) (by
      intro a; simp [eq_comm])

theorem uses_eq_exact (hm : 0 < m) {v : Fin L → Board m} (h : IsHamCycle v) (c : Fin L → Fin m)
    (e : ∀ a b, uses c a = uses c b) (a : Fin m) : uses c a = (m + 1) * fact (m - 1) := by
  have s := sum_uses c (List.finRange L)
  have const : ∀ k : List (Fin m), (k.map fun b => uses c b).sum = k.length * uses c a := by
    intro k
    induction k with
    | nil => simp
    | cons b k ih => rw [List.map_cons, List.sum_cons, ih, e b a, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  have s' : m * uses c a = L := by
    have := const (List.finRange m)
    rw [List.length_finRange] at this
    rw [← this]
    simpa [uses] using s
  have s' := s'.trans h.length_eq
  have f : fact (m + 1) = m * ((m + 1) * fact (m - 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [fact, Nat.add_sub_cancel]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (k + 1 + 1)]
  rw [f] at s'
  exact Nat.eq_of_mul_eq_mul_left hm s'

/-- Every balanced Hamilton cycle uses each leaf exactly `n (n-2)!` times. -/
theorem exactFrequency : ExactFrequency := by
  intro n hn L v ⟨h, c', hc', e⟩ c hc a
  have : c = c' := funext fun i => Edge.unique (hc i) (hc' i)
  subst this
  have := uses_eq_exact (by omega) h c e a
  rwa [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at this

end P63

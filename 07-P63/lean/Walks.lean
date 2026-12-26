import Interface
import Small

/-! Walks on the concrete star graph, and their trace. Used for every small case. -/
namespace P63.Small
open Star
variable {m L : Nat}

theorem swap_swap (i : Fin m) (a : Slot m) : swap i (swap i a) = a := by
  cases a with
  | none => simp [swap]
  | some k => by_cases h : k = i <;> simp [swap, h]

/-- The neighbour of `x` along leaf `i`. -/
def after (i : Fin m) (x : Board m) : Board m where
  atPos a := x.atPos (swap i a)
  inj a b h := by
    have e := x.inj _ _ h
    rw [← swap_swap i a, e, swap_swap]
  onto b := by
    obtain ⟨a, ha⟩ := x.onto b
    exact ⟨swap i a, by rw [swap_swap, ha]⟩

theorem edge_after (i : Fin m) (x : Board m) : Edge x (after i x) i := by
  intro a; simp [after, swap_swap]

theorem edge_iff {x y : Board m} {i : Fin m} : Edge x y i ↔ y = after i x := by
  constructor
  · intro h
    apply Board.ext
    intro a
    have := h (swap i a)
    rw [swap_swap] at this
    exact this
  · rintro rfl; exact edge_after i x

theorem mul_after (t x : Board m) (i : Fin m) : mul t (after i x) = after i (mul t x) := rfl

/-- The walk from `x` whose step number `t` uses leaf `C t`. -/
def walk (x : Board m) (C : Nat → Fin m) : Nat → Board m
  | 0 => x
  | t + 1 => after (C t) (walk x C t)

/-- Vertices from which the listed steps are taken. -/
def trace (x : Board m) : List (Fin m) → List (Board m)
  | [] => []
  | i :: l => x :: trace (after i x) l

def final (x : Board m) : List (Fin m) → Board m
  | [] => x
  | i :: l => final (after i x) l

theorem trace_walk (x : Board m) (C : Nat → Fin m) (k : Nat) : ∀ s,
    trace (walk x C s) ((List.range' s k).map C) = (List.range' s k).map (walk x C) ∧
    final (walk x C s) ((List.range' s k).map C) = walk x C (s + k) := by
  induction k with
  | zero => intro s; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s
    have := ih (s + 1)
    simp only [List.range'_succ, List.map_cons, trace, final]
    refine ⟨congrArg _ this.1, ?_⟩
    rw [show s + (k + 1) = s + 1 + k by omega]
    exact this.2

theorem periodic {x : Board m} {C : Nat → Fin m} (hC : ∀ t, C (t + L) = C t)
    (hx : walk x C L = x) : ∀ t, walk x C (t + L) = walk x C t := by
  intro t
  induction t with
  | zero => simpa [walk] using hx
  | succ t ih =>
    rw [show t + 1 + L = t + L + 1 by omega]
    simp only [walk, ih, hC]

theorem walk_mod {α : Type} {f : Nat → α} (h : ∀ t, f (t + L) = f t) (t : Nat) :
    f (t % L) = f t := by
  have key : ∀ q r, f (r + L * q) = f r := by
    intro q
    induction q with
    | zero => intro r; rfl
    | succ q ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  have := key (t / L) (t % L)
  rw [Nat.mod_add_div] at this
  exact this.symm

/-- Pigeonhole for lists. -/
theorem length_le {α : Type} : ∀ (l k : List α), l.Nodup → (∀ a, a ∈ l → a ∈ k) →
    l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, hn, hs => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (hs a (by simp))
    have hn' := List.nodup_cons.1 hn
    have := length_le l (p ++ q) hn'.2 (by
      intro b hb
      have h := hs b (by simp [hb])
      have ne : b ≠ a := fun e => hn'.1 (e ▸ hb)
      simp only [List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact .inl h
      · exact absurd h ne
      · exact .inr h)
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-! ### Bitsets -/

theorem bit_add {S u : Nat} (h : (S >>> u) % 2 = 0) (v : Nat) :
    ((S + (1 <<< u)) >>> v) % 2 = 0 ↔ (v ≠ u ∧ (S >>> v) % 2 = 0) := by
  have e : S + (1 <<< u) = S ||| (1 <<< u) := by
    rw [Nat.one_shiftLeft]
    have d : S = 2 ^ (u + 1) * (S / 2 ^ (u + 1)) + S % 2 ^ u := by
      rw [Nat.shiftRight_eq_div_pow] at h
      have a := Nat.div_add_mod S (2 ^ u)
      have b := Nat.div_add_mod (S / 2 ^ u) 2
      rw [h, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at b
      rw [← b] at a
      rw [Nat.pow_succ, Nat.mul_assoc]
      simpa using a.symm
    have lt : S % 2 ^ u < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos u)
    apply Nat.eq_of_testBit_eq
    intro i
    have lt2 : S % 2 ^ u + 2 ^ u < 2 ^ (u + 1) := by rw [Nat.pow_succ]; omega
    have lt3 : S % 2 ^ u < 2 ^ (u + 1) := by omega
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    conv => lhs; rw [d, Nat.add_assoc, Nat.testBit_two_pow_mul_add _ lt2]
    conv => rhs; rw [d, Nat.testBit_two_pow_mul_add _ lt3]
    split
    · rename_i hi
      rw [Nat.add_comm]
      by_cases hu : u = i
      · subst hu
        simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt]
      · rw [Nat.testBit_two_pow_add_gt (by omega)]
        simp [hu]
    · simp; omega
  have t (T : Nat) : (T >>> v) % 2 = 0 ↔ T.testBit v = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_false_iff_not]; omega
  rw [e, t, t, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun e => b e.symm, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, fun e => a e.symm⟩

/-- The bitset of a list of codes. -/
def mark : List Nat → Nat → Nat
  | [], S => S
  | u :: l, S => mark l (S ||| (1 <<< u))

theorem mark_bit : ∀ (l : List Nat) (S v : Nat), (mark l S).testBit v = true →
    S.testBit v = true ∨ v ∈ l
  | [], _, _, h => .inl h
  | u :: l, S, v, h => by
    rcases mark_bit l _ v h with h | h
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (by simp [(of_decide_eq_true h)])
    · exact .inr (by simp [h])

/-! ### Soundness of the arithmetic checker `StarSmall.valid` -/

def codes (n : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | x, i :: l => x :: codes n (StarSmall.flip n x i) l

def last (n : Nat) : Nat → List Nat → Nat
  | x, [] => x
  | x, i :: l => last n (StarSmall.flip n x i) l

theorem valid_sound (n init e tot : Nat) : ∀ (l : List Nat) (x S c len : Nat),
    StarSmall.valid n init e tot l x S c len = true →
    (codes n x l).Nodup ∧ (∀ u ∈ codes n x l, (S >>> u) % 2 = 0) ∧ last n x l = init
  | [], x, S, c, len, h => by
    simp only [StarSmall.valid, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨List.nodup_nil, by simp [codes], h.1.1⟩
  | i :: l, x, S, c, len, h => by
    unfold StarSmall.valid at h
    split at h
    · cases h
    · rename_i g
      have hx : (S >>> x) % 2 = 0 := by omega
      obtain ⟨nd, un, la⟩ := valid_sound n init e tot l _ _ _ _ h
      refine ⟨List.nodup_cons.2 ⟨fun hm => ((bit_add hx x).1 (un x hm)).1 rfl, nd⟩, ?_, la⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hx
      · exact ((bit_add hx u).1 (un u hu)).2

/-- Codes of the board trace agree with the arithmetic trace. -/
theorem codes_trace {n : Nat} {E : Board m → Nat}
    (step : ∀ i x, E (after i x) = StarSmall.flip n (E x) (i.val + 1)) :
    ∀ (l : List (Fin m)) (x : Board m),
      codes n (E x) (l.map fun i => i.val + 1) = (trace x l).map E ∧
      last n (E x) (l.map fun i => i.val + 1) = E (final x l)
  | [], _ => ⟨rfl, rfl⟩
  | i :: l, x => by
    have := codes_trace step l (after i x)
    simp only [List.map_cons, codes, last, trace, final, ← step]
    exact ⟨congrArg _ this.1, this.2⟩

/-- A certificate gives a Hamilton cycle on the graph. -/
theorem certified {n e : Nat} (E : Board m → Nat)
    (Einj : ∀ x y, E x = E y → x = y)
    (step : ∀ i x, E (after i x) = StarSmall.flip n (E x) (i.val + 1))
    (x₀ : Board m) (C : Nat → Fin m) (long : 3 ≤ L)
    (hC : ∀ t, C (t + L) = C t)
    (l : List Nat) (hl : l = (List.range' 0 L).map fun t => (C t).val + 1)
    (cert : StarSmall.valid n (E x₀) e L l (E x₀) 0 0 0 = true)
    (full : ∀ x : Board m, (mark (codes n (E x₀) l) 0).testBit (E x) = true) :
    IsHamCycle (fun i : Fin L => walk x₀ C i.val) ∧
    Colors (fun i : Fin L => walk x₀ C i.val) (fun i => C i.val) ∧
    ∀ t, walk x₀ C (t + L) = walk x₀ C t := by
  have hl' : l = ((List.range' 0 L).map C).map fun i => i.val + 1 := by
    rw [hl, List.map_map]; rfl
  obtain ⟨nd, _, la⟩ := valid_sound _ _ _ _ _ _ _ _ _ cert
  have tw := trace_walk x₀ C L 0
  have ct := codes_trace step ((List.range' 0 L).map C) x₀
  rw [← hl'] at ct
  have e1 : codes n (E x₀) l = (List.range' 0 L).map fun t => E (walk x₀ C t) := by
    rw [ct.1]
    have := tw.1
    simp only [walk] at this
    rw [this, List.map_map]; rfl
  have clo : walk x₀ C L = x₀ := by
    apply Einj
    have := tw.2
    simp only [walk, Nat.zero_add] at this
    rw [← this, ← ct.2, la]
  have per := periodic hC clo
  have col : Colors (fun i : Fin L => walk x₀ C i.val) (fun i => C i.val) := by
    intro i
    have : walk x₀ C (succ i).val = walk x₀ C (i.val + 1) := walk_mod per _
    show Edge _ (walk x₀ C (succ i).val) _
    rw [this]
    exact edge_after _ _
  refine ⟨⟨long, ?_, ?_, fun i => ⟨_, col i⟩⟩, col, per⟩
  · rw [e1] at nd
    intro i j h
    have h' : E (walk x₀ C i.val) = E (walk x₀ C j.val) := congrArg E h
    have p := List.pairwise_iff_getElem.1 nd
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_trichotomy i.val j.val with g | g | g
    · have := p i.val j.val (by simp) (by simp) g
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at this
      exact absurd h' this
    · exact g
    · have := p j.val i.val (by simp) (by simp) g
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at this
      exact absurd h'.symm this
  · intro x
    rcases mark_bit _ _ _ (full x) with h | h
    · simp at h
    · rw [e1] at h
      obtain ⟨t, ht, he⟩ := List.mem_map.1 h
      have : t < L := by simpa using (List.mem_range'_1.1 ht).2
      exact ⟨⟨t, this⟩, Einj _ _ he⟩

/-! ### Enumeration of all words with distinct digits -/

/-- `test` holds at the radix-`n` code of every extension by `k` further digits
that are distinct from each other and from `us`. -/
def full (test : Nat → Bool) (n : Nat) : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, acc => test acc
  | k + 1, us, w, acc =>
    (List.range n).all fun a => us.contains a || full test n k (a :: us) (w * n) (acc + w * a)

theorem full_step {test : Nat → Bool} {n k : Nat} {us : List Nat} {w acc : Nat}
    (h : full test n (k + 1) us w acc = true) {a : Nat} (ha : a < n) (hu : a ∉ us) :
    full test n k (a :: us) (w * n) (acc + w * a) = true := by
  have := List.all_eq_true.1 h a (List.mem_range.2 ha)
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · exact absurd (List.contains_iff_mem.1 h) hu
  · exact h

theorem rank_lt (a : Slot m) : rank a < m + 1 := by
  cases a with
  | none => simp [rank]
  | some i => simp [rank]

theorem rank_inj {a b : Slot m} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp [rank] at h ⊢
  omega

theorem rank_ne (x : Board m) {s t : Slot m} (h : s ≠ t) : rank (x.atPos s) ≠ rank (x.atPos t) :=
  fun e => h (x.inj _ _ (rank_inj e))

end P63.Small

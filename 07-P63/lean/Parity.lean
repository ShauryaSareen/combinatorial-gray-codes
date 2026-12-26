import Group

/-! The inversion parity is a homomorphism, and every star transposition is odd. -/
namespace P63
open Star
variable {m L : Nat}

theorem nodup_finRange (k : Nat) : (List.finRange k).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj h e
  simp at e
  omega

theorem perm_of_nodup {α : Type} [DecidableEq α] {l k : List α} (hl : l.Nodup) (hk : k.Nodup)
    (h : ∀ a, a ∈ l ↔ a ∈ k) : l.Perm k := by
  rw [List.perm_iff_count]
  intro a
  rw [hl.count, hk.count]
  simp [h]

theorem countP_eq_of_mem {α : Type} [DecidableEq α] {l k : List α} {p : α → Bool}
    (hl : l.Nodup) (hk : k.Nodup) (h : ∀ a, a ∈ k ↔ a ∈ l ∧ p a = true) :
    l.countP p = k.length := by
  rw [List.countP_eq_length_filter]
  exact (perm_of_nodup (hl.filter _) hk (by simp [h])).length_eq

theorem countP_xor {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ a ∈ l, r a = (p a ^^ q a)) :
    l.countP r % 2 = (l.countP p + l.countP q) % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have e := h a List.mem_cons_self
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at e <;> simp [e] <;> omega

theorem rank_inj {a b : Slot m} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp [rank, Fin.ext_iff] at h ⊢ <;> omega
theorem rank_ne {a b : Slot m} (h : a ≠ b) : rank a ≠ rank b := fun e => h (rank_inj e)

theorem mem_slots (a : Slot m) : a ∈ slots m := by
  cases a <;> simp [slots]
theorem nodup_slots : (slots m).Nodup := by
  rw [slots, List.nodup_cons]
  refine ⟨by simp, ?_⟩
  exact List.Pairwise.map _ (fun a b h e => h (Option.some.inj e)) (nodup_finRange m)

theorem mem_slotPairs (p : Slot m × Slot m) : p ∈ slotPairs m ↔ rank p.1 < rank p.2 := by
  simp only [slotPairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq,
    and_iff_right_iff_imp]
  exact fun _ => ⟨p.1, mem_slots _, p.2, mem_slots _, rfl⟩
theorem nodup_slotPairs : (slotPairs m).Nodup := by
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => List.Pairwise.map _ (fun b c h e => h (Prod.mk.inj e).2) nodup_slots, ?_⟩
  refine List.Pairwise.imp ?_ (nodup_slots (m := m))
  intro a b h x hx y hy e
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  exact h (Prod.mk.inj e).1

/-- Sort a pair by rank. -/
def sort2 (p : Slot m × Slot m) : Slot m × Slot m :=
  if rank p.1 < rank p.2 then p else (p.2, p.1)

theorem perm_sorted (y : Board m) :
    ((slotPairs m).map fun p => sort2 (y.atPos p.1, y.atPos p.2)).Perm (slotPairs m) := by
  apply perm_of_nodup _ nodup_slotPairs
  · rintro ⟨a, b⟩
    simp only [List.mem_map, mem_slotPairs]
    constructor
    · rintro ⟨⟨c, d⟩, h, e⟩
      have ne : c ≠ d := by rintro rfl; exact absurd h (Nat.lt_irrefl _)
      have := rank_ne fun e => ne (y.inj _ _ e)
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      rw [← e1, ← e2]
      unfold sort2
      split <;> simp_all <;> omega
    · intro h
      have ne : a ≠ b := by rintro rfl; exact absurd h (Nat.lt_irrefl _)
      have := rank_ne fun e => ne ((inv y).inj _ _ e)
      refine ⟨sort2 ((inv y).atPos a, (inv y).atPos b), ?_, ?_⟩
      · unfold sort2; split <;> simp_all <;> omega
      · unfold sort2; split
        · simp_all
        · simp at h ⊢; omega
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (nodup_slotPairs (m := m))
    rintro ⟨a, b⟩ ⟨c, d⟩ h k ne e
    rw [mem_slotPairs] at h k
    simp only [sort2] at e h k
    split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨e, f⟩ := e <;> have e := y.inj _ _ e <;> have f := y.inj _ _ f <;>
      subst e <;> subst f
    · exact ne rfl
    · omega
    · omega
    · exact ne rfl

theorem parity_mul (x y : Board m) : parity (mul x y) = (parity x + parity y) % 2 := by
  have h := countP_xor (slotPairs m)
    (fun p => decide (rank (x.atPos (sort2 (y.atPos p.1, y.atPos p.2)).2) <
      rank (x.atPos (sort2 (y.atPos p.1, y.atPos p.2)).1)))
    (fun p => decide (rank (y.atPos p.2) < rank (y.atPos p.1)))
    (fun p => decide (rank ((mul x y).atPos p.2) < rank ((mul x y).atPos p.1))) (by
      rintro ⟨a, b⟩ h
      rw [mem_slotPairs] at h
      have ne : a ≠ b := by rintro rfl; exact absurd h (Nat.lt_irrefl _)
      have h1 := rank_ne fun e => ne (y.inj _ _ e)
      have h2 := rank_ne fun e => ne ((mul x y).inj _ _ e)
      simp only [mul_apply, sort2] at h2 ⊢
      split
      · rw [show decide (rank (y.atPos b) < rank (y.atPos a)) = false by simp; omega]
        simp
      · rw [show decide (rank (y.atPos b) < rank (y.atPos a)) = true by simp; omega]
        simp only [Bool.xor_true]
        rw [← decide_not]
        congr 1
        apply propext
        omega)
  have k := (perm_sorted y).countP_eq
    (fun p => decide (rank (x.atPos p.2) < rank (x.atPos p.1)))
  rw [List.countP_map] at k
  simp only [parity, inversions]
  rw [h, Nat.add_mod]
  congr 3

@[simp] theorem parity_lt (x : Board m) : parity x < 2 := Nat.mod_lt _ (by decide)
@[simp] theorem parity_one : parity (one m) = 0 := by
  have := parity_mul (one m) (one m)
  have := parity_lt (one m)
  simp only [mul_one] at *
  omega
@[simp] theorem parity_inv (x : Board m) : parity (inv x) = parity x := by
  have h := parity_mul x (inv x)
  have := parity_lt x
  have := parity_lt (inv x)
  rw [mul_inv, parity_one] at h
  omega
theorem parity_pow (t : Board m) (k : Nat) : parity (pow t k) = k * parity t % 2 := by
  induction k with
  | zero => simp [pow]
  | succ k ih => rw [pow_succ, parity_mul, ih, Nat.succ_mul]; omega
theorem parity_conj (q x : Board m) : parity (mul q (mul x (inv q))) = parity x := by
  have := parity_lt x
  rw [parity_mul, parity_mul, parity_inv]; omega
theorem parity_move (p t x : Board m) :
    parity (move p t x) = (parity p + parity t + parity x) % 2 := by
  rw [move, parity_mul, parity_mul, parity_inv]; omega

/-- Exchange two entries. -/
def exch (a b : Slot m) : Board m :=
  have h : ∀ s : Slot m, (fun s => if s = a then b else if s = b then a else s)
      ((fun s => if s = a then b else if s = b then a else s) s) = s := by
    intro s
    by_cases h : s = a
    · subst h; by_cases e : b = s <;> simp [e]
    · by_cases k : s = b
      · subst k; simp [h]
      · simp [h, k]
  ⟨fun s => if s = a then b else if s = b then a else s,
    fun x y e => by rw [← h x, ← h y]; exact congrArg (fun s => if s = a then b else if s = b then a else s) e,
    fun x => ⟨_, h x⟩⟩
theorem exch_apply (a b s : Slot m) :
    (exch a b).atPos s = if s = a then b else if s = b then a else s := rfl
@[simp] theorem exch_left (a b : Slot m) : (exch a b).atPos a = b := by simp [exch_apply]
@[simp] theorem exch_right (a b : Slot m) : (exch a b).atPos b = a := by
  by_cases h : b = a <;> simp [exch_apply, h]
theorem exch_other {a b s : Slot m} (h : s ≠ a) (k : s ≠ b) : (exch a b).atPos s = s := by
  simp [exch_apply, h, k]

/-- Some bijection sends two given distinct slots to two given distinct slots. -/
theorem exists_two {a b c d : Slot m} (h : a ≠ b) (k : c ≠ d) :
    ∃ q : Board m, q.atPos a = c ∧ q.atPos b = d := by
  have e : (exch a c).atPos b ≠ c := fun e => h (((exch a c).inj _ _ ((exch_left a c).trans e.symm)))
  refine ⟨mul (exch ((exch a c).atPos b) d) (exch a c), ?_, ?_⟩
  · rw [mul_apply, exch_left, exch_other e.symm k]
  · simp

theorem tau_eq_exch (i : Fin m) : tau i = exch none (some i) := by
  apply Board.ext
  intro a
  cases a with
  | none => simp
  | some k => by_cases h : k = i <;> simp [h, exch_apply, swap]

theorem exch_conj {q : Board m} {a b c d : Slot m} (h : q.atPos a = c) (k : q.atPos b = d) :
    exch c d = mul q (mul (exch a b) (inv q)) := by
  apply Board.ext
  intro s
  obtain ⟨s, rfl⟩ := q.onto s
  subst h k
  by_cases h : s = a
  · subst h; simp
  by_cases k : s = b
  · subst k; simp
  rw [exch_other (fun e => h (q.inj _ _ e)) (fun e => k (q.inj _ _ e))]
  simp [exch_other h k]

theorem parity_tau_first (hm : 0 < m) : parity (tau (⟨0, hm⟩ : Fin m)) = 1 := by
  have : inversions (tau (⟨0, hm⟩ : Fin m)) = 1 := by
    refine countP_eq_of_mem (k := [(none, some ⟨0, hm⟩)]) nodup_slotPairs (by simp) ?_
    rintro ⟨a, b⟩
    simp only [mem_slotPairs, List.mem_singleton, tau_apply, decide_eq_true_eq]
    constructor
    · rintro h; cases h; simp [rank]
    · rintro ⟨h, k⟩
      cases a <;> cases b <;> simp only [rank, swap] at h k ⊢
      · omega
      · rename_i j
        by_cases c : j = ⟨0, hm⟩
        · rw [c]
        · simp only [c, if_false] at k
          omega
      · omega
      · rename_i i j
        have hi : (i = ⟨0, hm⟩) ↔ i.val = 0 := by simp [Fin.ext_iff]
        have hj : (j = ⟨0, hm⟩) ↔ j.val = 0 := by simp [Fin.ext_iff]
        by_cases c : i = ⟨0, hm⟩ <;> by_cases d : j = ⟨0, hm⟩ <;> simp [c, d] at k <;> omega
  rw [parity, this]

theorem parity_exch {a b : Slot m} (h : a ≠ b) : parity (exch a b) = 1 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · cases a with
      | none => cases b with
        | none => exact absurd rfl h
        | some i => exact i.elim0
      | some i => exact i.elim0
    · exact h'
  obtain ⟨q, h1, h2⟩ := exists_two (a := none) (b := some ⟨0, hm⟩) (by simp) h
  rw [exch_conj h1 h2, parity_conj, ← tau_eq_exch, parity_tau_first]

@[simp] theorem parity_tau (i : Fin m) : parity (tau i) = 1 := by
  rw [tau_eq_exch, parity_exch (by simp)]

theorem Edge.parity {x y : Board m} {i : Fin m} (h : Edge x y i) :
    P63.parity y = (P63.parity x + 1) % 2 := by
  rw [edge_iff.mp h, parity_mul, parity_tau]
theorem Adj.parity {x y : Board m} (h : Adj x y) : P63.parity y = (P63.parity x + 1) % 2 :=
  h.elim fun _ => Edge.parity
theorem Adj.parity_ne {x y : Board m} (h : Adj x y) : P63.parity x ≠ P63.parity y := by
  have := h.parity
  omega

theorem parity_turn (hm : 0 < m) : parity (turn m) = (m - 1) % 2 := by
  have : inversions (turn m) = m - 1 := by
    have e := countP_eq_of_mem (l := slotPairs m)
      (p := fun p => decide (rank ((turn m).atPos p.2) < rank ((turn m).atPos p.1)))
      (k := (List.finRange (m-1)).map fun i =>
        ((some ⟨i.val, by omega⟩, some ⟨m-1, by omega⟩) : Slot m × Slot m))
      nodup_slotPairs
      (List.Pairwise.map _ (fun a b h e => h (by
        have := (Prod.mk.inj e).1
        simp only [Option.some.injEq, Fin.mk.injEq] at this
        exact Fin.ext this)) (nodup_finRange _)) (by
      rintro ⟨a, b⟩
      simp only [mem_slotPairs, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i, h⟩
        cases h
        have := i.isLt
        simp only [rank, turn_some, succ]
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
        omega
      · rintro ⟨h, k⟩
        cases a <;> cases b <;> simp only [rank, turn_none, turn_some, succ] at h k
        · omega
        · omega
        · omega
        · rename_i i j
          have hi := i.isLt
          have hj := j.isLt
          have : j.val = m - 1 := by
            by_cases c : j.val + 1 = m
            · omega
            · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m),
                Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at k
              omega
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          simp only [Prod.mk.injEq, Option.some.injEq, true_and]
          exact Fin.ext this.symm)
    simpa [inversions] using e
  rw [parity, this]

/-- The twist preserves parity exactly when `t` has the parity of the leaf rotation. -/
theorem parity_twist (hm : 0 < m) (t x : Board m) :
    parity (twist t x) = ((m - 1) + parity t + parity x) % 2 := by
  rw [twist, parity_move, parity_turn hm]; omega

theorem neg_one_pow (k : Nat) : (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih]; split <;> split <;> omega

theorem sign_iff (t : Board m) (k : Nat) : sign t = (-1) ^ k ↔ parity t = k % 2 := by
  have := parity_lt t
  rw [neg_one_pow, sign]
  split <;> split <;> simp <;> omega

theorem sign_mul (x y : Board m) : sign (mul x y) = sign x * sign y := by
  have := parity_lt x
  have := parity_lt y
  unfold sign
  rw [parity_mul]
  split <;> split <;> split <;> simp <;> omega

end P63

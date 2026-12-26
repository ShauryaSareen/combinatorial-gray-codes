import Relabel

/-! Balance follows from a color-transitive shift, and the block-indexed form
`Fin m × Fin d` of the lift gives one cyclic index. -/
namespace P63
open Star StarLift
variable {m d L : Nat}

theorem add_mod_split {a b : Nat} (ha : a < L) (hb : b < L) :
    (a + b) % L = if a + b < L then a + b else a + b - L := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem plus_val (i : Fin L) (s : Nat) :
    (plus i s).val = if i.val + s % L < L then i.val + s % L else i.val + s % L - L := by
  have hi := i.isLt
  have hs := Nat.mod_lt s (show 0 < L by omega)
  rw [← add_mod_split hi hs]
  simp [plus]

theorem plus_inj {i j : Fin L} {s : Nat} (h : plus i s = plus j s) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have h := congrArg Fin.val h
  rw [plus_val, plus_val] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem plus_plus (i : Fin L) (s r : Nat) : plus (plus i s) r = plus i (s + r) := by
  simp [plus, Nat.add_assoc]
theorem plus_onto (j : Fin L) (s : Nat) : ∃ i, plus i s = j := by
  have hj := j.isLt
  have hs := Nat.mod_lt s (show 0 < L by omega)
  refine ⟨plus j (L - s % L), ?_⟩
  apply Fin.ext
  rw [plus_val, plus_val]
  by_cases h : s % L = 0
  · simp [h, hj]
  · rw [Nat.mod_eq_of_lt (show L - s % L < L by omega)]
    split <;> split <;> omega
theorem succ_plus (i : Fin L) (s : Nat) : succ (plus i s) = plus (succ i) s := by
  simp only [succ, plus, Fin.mk.injEq, Nat.mod_add_mod]
  congr 1; omega

theorem countP_shift (s : Nat) (f : Fin L → Bool) :
    (List.finRange L).countP (fun i => f (plus i s)) = (List.finRange L).countP f := by
  have p : ((List.finRange L).map fun i => plus i s).Perm (List.finRange L) := by
    apply perm_of_nodup _ (nodup_finRange L)
    · intro a
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact plus_onto a s
    · exact List.Pairwise.map _ (fun a b h e => h (plus_inj e)) (nodup_finRange L)
  have h := p.countP_eq f
  rw [List.countP_map] at h
  exact h

/-- A Hamilton cycle with a color-transitive shift uses all colors equally often. -/
theorem balanced_of_colorTransitive {v : Fin L → Board m} (h : IsHamCycle v)
    (hs : ColorTransitive v) : IsBalanced v := by
  obtain ⟨p, t, hp, trans, _, s, shift⟩ := hs
  refine ⟨h, fun i => Classical.choose (h.adj i), fun i => Classical.choose_spec (h.adj i), ?_⟩
  generalize hc : (fun i => Classical.choose (h.adj i)) = c
  have col : ∀ i, Edge (v i) (v (succ i)) (c i) := by
    subst hc; exact fun i => Classical.choose_spec (h.adj i)
  have step : ∀ a b, p.atPos (some a) = some b → uses c a = uses c b := by
    intro a b hab
    rw [uses, uses, ← countP_shift s (fun i => decide (c i = b))]
    apply List.countP_congr
    intro i _
    simp only [decide_eq_true_eq]
    cases hq : p.atPos (some (c i)) with
    | none => exact absurd (p.inj _ _ (hq.trans hp.symm)) (by simp)
    | some e =>
      have hE := move_edge hp hq (t := t) (col i)
      rw [shift, shift, ← succ_plus] at hE
      have := Edge.unique (col (plus i s)) hE
      rw [this]
      constructor
      · intro h; rw [h, hab] at hq; exact (Option.some.inj hq).symm
      · intro h; rw [h, ← hab] at hq; exact Option.some.inj (p.inj _ _ hq)
  intro a b
  obtain ⟨j, hj⟩ := trans a b
  clear hc
  induction j generalizing b with
  | zero => rw [Option.some.inj (show some a = some b from hj)]
  | succ j ih =>
    rw [pow_succ, mul_apply] at hj
    cases hq : (pow p j).atPos (some a) with
    | none => exact absurd ((pow p j).inj _ _ (hq.trans (pow_fix hp j).symm)) (by simp)
    | some e => rw [hq] at hj; exact (ih e hq).trans (step e b hj)

theorem balanced_of_twist {v : Fin L → Board m} {t : Board m} (hm : 0 < m) (ht : Admissible t)
    (h : IsHamCycle v) (hs : ShiftInvariant v (twist t)) : IsBalanced v :=
  balanced_of_colorTransitive h (ht.colorTransitive hm hs)

/-! ### Block index -/

/-- Read a block-indexed walk with one index: block `k / d`, place `k % d`. -/
def flat (w : Fin m × Fin d → Board m) (k : Fin (m * d)) : Board m :=
  w (⟨k.val / d, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
      rintro rfl; exact absurd k.isLt (by simp)))).2 k.isLt⟩,
    ⟨k.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      rintro rfl; exact absurd k.isLt (by simp)))⟩)

theorem flat_at (w : Fin m × Fin d → Board m) (j : Fin m) (i : Fin d) (k : Fin (m * d))
    (h : k.val = d * j.val + i.val) : flat w k = w (j, i) := by
  have hi := i.isLt
  unfold flat
  congr 1
  apply Prod.ext <;> apply Fin.ext <;> dsimp only
  · rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  · rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem index_exists (k : Fin (m * d)) : ∃ (j : Fin m) (i : Fin d), k.val = d * j.val + i.val := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact absurd k.isLt (by simp))
  exact ⟨⟨k.val / d, (Nat.div_lt_iff_lt_mul hd).2 k.isLt⟩, ⟨k.val % d, Nat.mod_lt _ hd⟩,
    (Nat.div_add_mod _ _).symm⟩

theorem index_lt (j : Fin m) (i : Fin d) : d * j.val + i.val < m * d := by
  have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt j.isLt)
  have hi := i.isLt
  rw [Nat.mul_succ, Nat.mul_comm d m] at this
  omega

/-- The block-indexed conclusion of `Star.starLift` is a Hamilton cycle in the sense of
`IsHamCycle`; a map advancing blocks by one is a shift by `d`. -/
theorem flat_hamCycle [NeZero m] [NeZero d] {w : Fin m × Fin d → Board m}
    {c : Fin m × Fin d → Fin m} (h : Balanced Edge w c) (long : 3 ≤ m * d) :
    IsHamCycle (flat w) where
  long := long
  inj a b e := by
    obtain ⟨j, i, ha⟩ := index_exists a
    obtain ⟨l, k, hb⟩ := index_exists b
    rw [flat_at w j i a ha, flat_at w l k b hb] at e
    have := h.2.1 _ _ e
    cases this
    exact Fin.ext (ha.trans hb.symm)
  onto x := by
    obtain ⟨⟨j, i⟩, hx⟩ := h.1 x
    exact ⟨⟨_, index_lt j i⟩, (flat_at w j i _ rfl).trans hx⟩
  adj a := by
    obtain ⟨j, i, ha⟩ := index_exists a
    have e := h.2.2.1 j i
    refine ⟨c (j, i), ?_⟩
    rw [flat_at w j i a ha, flat_at w (follows j i).1 (follows j i).2 (succ a) ?_]
    · exact e
    · have hi := i.isLt
      have hj := j.isLt
      have hl := index_lt j i
      simp only [succ, follows, next]
      by_cases c1 : i.val + 1 < d
      · have := index_lt j ⟨i.val + 1, c1⟩
        simp only [c1, if_true, dif_pos]
        rw [Nat.mod_eq_of_lt (by simp at this; omega)]
        omega
      · simp only [c1, if_false]
        by_cases c2 : j.val + 1 < m
        · have : d * j.val + d + 0 < m * d := index_lt ⟨j.val + 1, c2⟩ ⟨0, by omega⟩
          simp only [c2, dif_pos, Nat.mul_succ]
          rw [Nat.mod_eq_of_lt (by omega)]
          simp; omega
        · simp only [c2, dif_neg, not_false_eq_true]
          have : a.val + 1 = m * d := by
            have e : j.val = m - 1 := by omega
            have f : m * d = d * (m - 1) + d := by
              rw [← Nat.mul_succ, Nat.mul_comm]; congr 1; omega
            rw [ha, e, f]; omega
          rw [this, Nat.mod_self]; simp

theorem flat_shift [NeZero m] {w : Fin m × Fin d → Board m} {F : Board m → Board m}
    (h : ∀ j i, F (w (j, i)) = w (next j, i)) : ShiftInvariant (flat w) F := by
  refine ⟨d, fun a => ?_⟩
  obtain ⟨j, i, ha⟩ := index_exists a
  have hi := i.isLt
  have hj := j.isLt
  rw [flat_at w j i a ha, h, flat_at w (next j) i]
  simp only [plus, next]
  by_cases c2 : j.val + 1 < m
  · have := index_lt ⟨j.val + 1, c2⟩ i
    simp only [c2, dif_pos, Nat.mul_succ] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [c2, dif_neg, not_false_eq_true]
    have f : m * d = d * j.val + d := by
      rw [← Nat.mul_succ, Nat.mul_comm]; congr 1; omega
    rw [ha, show d * j.val + i.val + d = m * d + i.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by rw [f]; omega)]
    simp

end P63

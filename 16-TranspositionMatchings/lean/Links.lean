/-! # C10: choosing one link edge from every pair without closing a cycle

`ends i b` are the two ends of candidate `b` of link `i`, in the graph obtained by contracting the paths built
so far. If there are no loops and no vertex meets three candidates, one candidate per link can be chosen so
that the chosen edges form a forest. "Forest" is stated as: every nonempty set of chosen edges has a vertex
lying on exactly one of them. -/
namespace Round09.C10
open Classical

/-- Choosing one of two places per index so that every colour in use is hit. All colours except possibly
`star` occur at two places or more. -/
theorem choose_hit {ι κ : Type _} : ∀ (n : Nat) (I : List ι), I.length = n → ∀ (c : ι → Bool → Option κ)
    (star : Option κ), (∀ i ∈ I, ∀ b k, c i b = some k → some k ≠ star →
      ∃ j ∈ I, ∃ b', ¬(j = i ∧ b' = b) ∧ c j b' = some k) →
    ∃ g : ι → Bool, ∀ i ∈ I, ∀ b k, c i b = some k → ∃ j ∈ I, c j (g j) = some k := by
  intro n
  induction n with
  | zero =>
    intro I h c star _
    have : I = [] := List.length_eq_zero_iff.1 h
    subst this; exact ⟨fun _ => false, by simp⟩
  | succ n ih =>
    intro I h c star two
    -- the place to serve now: one carrying `star` if there is one
    have start : ∃ i0 ∈ I, ∃ b0, ∀ i ∈ I, ∀ b k, c i b = some k → some k = star → c i0 b0 = some k := by
      by_cases e : ∃ i ∈ I, ∃ b k, c i b = some k ∧ some k = star
      · obtain ⟨i, hi, b, k, hk, hs⟩ := e
        exact ⟨i, hi, b, fun _ _ _ k' _ hs' => by rw [hk, hs, hs']⟩
      · cases I with
        | nil => simp at h
        | cons i I => exact ⟨i, by simp, false, fun j hj b k hk hs => absurd ⟨j, hj, b, k, hk, hs⟩ e⟩
    obtain ⟨i0, h0, b0, serve⟩ := start
    have mem : ∀ j, j ∈ I → j ≠ i0 → j ∈ I.erase i0 := fun j hj ne => (List.mem_erase_of_ne ne).2 hj
    let c' : ι → Bool → Option κ := fun i b => if i = i0 ∨ c i b = c i0 b0 then none else c i b
    have c'_some : ∀ i b k, c' i b = some k → i ≠ i0 ∧ c i b ≠ c i0 b0 ∧ c i b = some k := by
      intro i b k hk
      by_cases e : i = i0 ∨ c i b = c i0 b0
      · simp [c', e] at hk
      · rw [show c' i b = c i b from if_neg e] at hk
        exact ⟨fun h => e (.inl h), fun h => e (.inr h), hk⟩
    obtain ⟨g, hg⟩ := ih (I.erase i0) (by rw [List.length_erase_of_mem h0, h]; rfl) c' (c i0 (!b0)) (by
      intro i hi b k hk ns
      obtain ⟨_, h2, h3⟩ := c'_some i b k hk
      have iI := List.mem_of_mem_erase hi
      have kstar : some k ≠ star := fun e => h2 (by rw [h3, serve i iI b k h3 e])
      obtain ⟨j, hj, b', hne, hjk⟩ := two i iI b k h3 kstar
      have k0 : c j b' ≠ c i0 b0 := fun e => h2 (by rw [h3, ← hjk, e])
      have ji : j ≠ i0 := by
        rintro rfl
        by_cases e : b' = b0
        · subst e; exact k0 rfl
        · have : b' = !b0 := by cases b' <;> cases b0 <;> simp_all
          subst this; exact ns hjk.symm
      refine ⟨j, mem j hj ji, b', hne, ?_⟩
      rw [show c' j b' = c j b' from if_neg (fun e => e.elim ji k0)]; exact hjk)
    refine ⟨fun i => if i = i0 then b0 else g i, ?_⟩
    intro i hi b k hk
    by_cases e : c i b = c i0 b0
    · exact ⟨i0, h0, by simp [← e, hk]⟩
    · by_cases ii : i = i0
      · subst ii
        -- the other place of `i0`
        by_cases s : some k = star
        · exact absurd (by rw [hk, serve i hi b k hk s]) e
        · obtain ⟨j, hj, b', hne, hjk⟩ := two i hi b k hk s
          have k0 : c j b' ≠ c i b0 := fun e' => e (by rw [hk, ← hjk, e'])
          have ji : j ≠ i := by
            rintro rfl
            have h1 : b ≠ b0 := fun h => e (by rw [h])
            have h2 : b' ≠ b0 := fun h => k0 (by rw [h])
            exact hne ⟨rfl, by cases b <;> cases b' <;> cases b0 <;> simp_all⟩
          obtain ⟨m, hm, hmk⟩ := hg j (mem j hj ji) b' k (by
            rw [show c' j b' = c j b' from if_neg (fun e => e.elim ji k0)]; exact hjk)
          obtain ⟨m1, _, m3⟩ := c'_some _ _ _ hmk
          exact ⟨m, List.mem_of_mem_erase hm, by simp [m1, m3]⟩
      · obtain ⟨m, hm, hmk⟩ := hg i (mem i hi ii) b k (by
          rw [show c' i b = c i b from if_neg (fun h => h.elim ii e)]; exact hk)
        obtain ⟨m1, _, m3⟩ := c'_some _ _ _ hmk
        exact ⟨m, List.mem_of_mem_erase hm, by simp [m1, m3]⟩

/-- Edge `p` lies on vertex `v`. -/
def On {ι V : Type _} (ends : ι × Bool → V × V) (p : ι × Bool) (v : V) : Prop :=
  (ends p).1 = v ∨ (ends p).2 = v

/-- Connected through shared vertices. -/
inductive Linked {ι V : Type _} (ends : ι × Bool → V × V) (p : ι × Bool) : ι × Bool → Prop
  | refl : Linked ends p p
  | step {q r v} : Linked ends p q → On ends q v → On ends r v → Linked ends p r

theorem Linked.trans {ι V : Type _} {ends : ι × Bool → V × V} {p q r : ι × Bool}
    (h : Linked ends p q) (k : Linked ends q r) : Linked ends p r := by
  induction k with
  | refl => exact h
  | step _ a b ih => exact .step ih a b

theorem Linked.symm {ι V : Type _} {ends : ι × Bool → V × V} {p q : ι × Bool}
    (h : Linked ends p q) : Linked ends q p := by
  induction h with
  | refl => exact .refl
  | step _ a b ih => exact (Linked.step .refl b a).trans ih

/-- **Link selection.** -/
theorem select {ι V : Type _} (I : List ι) (all : ∀ i, i ∈ I) (ends : ι × Bool → V × V)
    (noLoop : ∀ p, (ends p).1 ≠ (ends p).2)
    (degree : ∀ v p q r, On ends p v → On ends q v → On ends r v → p = q ∨ p = r ∨ q = r) :
    ∃ f : ι → Bool, ∀ T : ι × Bool → Prop, (∀ i b, T (i, b) → b = f i) → (∃ p, T p) →
      ∃ v p, T p ∧ On ends p v ∧ (ends p).1 ≠ (ends p).2 ∧ ∀ q, T q → On ends q v → q = p := by
  let full (p : ι × Bool) : Prop := ∀ q, Linked ends p q → ∀ v, On ends q v → ∃ r, r ≠ q ∧ On ends r v
  let c (i : ι) (b : Bool) : Option (ι × Bool → Prop) :=
    if full (i, b) then some (Linked ends (i, b)) else none
  have c_some : ∀ i b k, c i b = some k → full (i, b) ∧ Linked ends (i, b) = k := by
    intro i b k h
    by_cases e : full (i, b)
    · simp only [c, if_pos e, Option.some.injEq] at h; exact ⟨e, h⟩
    · simp [c, e] at h
  obtain ⟨g, hg⟩ := choose_hit I.length I rfl c none (by
    intro i _ b k hk _
    obtain ⟨hf, rfl⟩ := c_some i b k hk
    obtain ⟨⟨j, b'⟩, hne, hr⟩ := hf (i, b) .refl _ (.inl rfl)
    have lk : Linked ends (i, b) (j, b') := .step .refl (.inl rfl) hr
    refine ⟨j, all j, b', fun ⟨h1, h2⟩ => hne (by rw [h1, h2]), ?_⟩
    have fj : full (j, b') := fun q hq => hf q (lk.trans hq)
    simp only [c, if_pos fj, Option.some.injEq]
    funext q; exact propext ⟨fun h => lk.trans h, fun h => lk.symm.trans h⟩)
  refine ⟨fun i => !(g i), fun T sub ⟨p, hp⟩ => ?_⟩
  refine Classical.byContradiction fun no => ?_
  -- every vertex of an edge in `T` lies on a second edge of `T`
  have second : ∀ q v, T q → On ends q v → ∃ r, T r ∧ r ≠ q ∧ On ends r v := by
    intro q v hq hv
    refine Classical.byContradiction fun h => no ⟨v, q, hq, hv, noLoop q, fun r hr hrv => ?_⟩
    exact Classical.byContradiction fun ne => h ⟨r, hr, ne, hrv⟩
  have closed : ∀ q, Linked ends p q → T q := by
    intro q hq
    induction hq with
    | refl => exact hp
    | @step q r v _ hqv hrv ih =>
      obtain ⟨s, hs, ne, hsv⟩ := second q v ih hqv
      rcases degree v q s r hqv hsv hrv with h | h | h
      · exact absurd h.symm ne
      · exact h ▸ ih
      · exact h ▸ hs
  have fp : full p := fun q hq v hv => by
    obtain ⟨r, _, h1, h2⟩ := second q v (closed q hq) hv; exact ⟨r, h1, h2⟩
  obtain ⟨j, _, hj⟩ := hg p.1 (all _) p.2 (Linked ends p) (by simp only [c, if_pos fp])
  obtain ⟨_, e⟩ := c_some _ _ _ hj
  have : Linked ends p (j, g j) := by rw [← e]; exact .refl
  have := sub j (g j) (closed _ this)
  cases h : g j <;> simp [h] at this

/-- The hypotheses can be met with a cycle present: one link whose two candidates are parallel. -/
theorem select_nonvacuous : ∃ ends : Unit × Bool → Bool × Bool, (∀ p, (ends p).1 ≠ (ends p).2) ∧
    ∀ v p q r, On ends p v → On ends q v → On ends r v → p = q ∨ p = r ∨ q = r := by
  refine ⟨fun _ => (false, true), by simp, ?_⟩
  rintro _ ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ _ _ _
  cases a <;> cases b <;> cases c <;> simp

end Round09.C10
#print axioms Round09.C10.select

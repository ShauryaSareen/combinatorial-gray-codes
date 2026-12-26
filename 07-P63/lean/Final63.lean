import Quotient63
namespace P63.Q
open Star
variable {k : Nat}

/-! ### Trail toolkit -/
theorem Trail.two {t : Board k} {q q' : QV k} {s : Int} (e : Step t q q' s) : Trail t [q, q'] s := by
  have := Trail.cons e (.one q'); rwa [Int.add_zero] at this
theorem Trail.ne {t : Board k} {l v} (r : Trail t l v) : l ≠ [] := by cases r <;> simp

/-- join two trails by a step -/
theorem Trail.join {t : Board k} {l l' : List (QV k)} {a b s : Int} (r : Trail t l a)
    (r' : Trail t l' b) (e : Step t (l.getLast r.ne) (l'.head r'.ne) s) :
    Trail t (l ++ l') (a + s + b) := by
  induction r with
  | one q =>
    cases r' with
    | one p => rw [Int.zero_add]; exact .cons e (.one p)
    | cons f r2 => rw [Int.zero_add]; exact .cons e (.cons f r2)
  | cons f r2 ih =>
    have := Trail.cons f (ih (by simpa using e))
    rw [← Int.add_assoc, ← Int.add_assoc] at this
    exact this

theorem edge_symm' {a b : Board k} {i} (h : Edge a b i) : Edge b a i := edge_symm h
theorem Step.symm {t : Board k} {q q' : QV k} {s : Int} (e : Step t q q' s) : Step t q' q (-s) := by
  cases e with
  | flat a b i e => exact .flat b a i (edge_symm e)
  | up a h z => exact .down a h _
  | down a h z => rw [Int.neg_neg]; exact .up a h z

theorem Trail.reverse {t : Board k} {l : List (QV k)} {v : Int} (r : Trail t l v) :
    Trail t l.reverse (-v) := by
  induction r with
  | one q => simpa using Trail.one (t := t) q
  | @cons q q' l s v e r ih =>
    rw [List.reverse_cons]
    have := ih.join (.one q) (s := -s) (by simpa using e.symm)
    rw [show -(s+v) = -v + -s + 0 by omega]; exact this

/-- read the voltages of a trail as a function of the index -/
theorem Trail.fn {t : Board k} {l : List (QV k)} {v : Int} (r : Trail t l v) :
    ∃ s : Nat → Int, sum s (l.length - 1) = v ∧
      ∀ i a b, l[i]? = some a → l[i+1]? = some b → Step t a b (s i) := by
  induction r with
  | one q => exact ⟨fun _ => 0, rfl, by intro i a b _ h; simp at h⟩
  | @cons q q' l s v e r ih =>
    obtain ⟨f, hf, hs⟩ := ih
    refine ⟨fun n => match n with | 0 => s | n+1 => f n, ?_, ?_⟩
    · have gen (n : Nat) : sum (fun n => match n with | 0 => s | n+1 => f n) (n+1) = s + sum f n := by
        induction n with
        | zero => simp [sum]
        | succ n ih => rw [sum, ih]; simp only [sum]; omega
      rw [← hf]; exact gen _
    · intro i a b ha hb
      cases i with
      | zero => simp at ha hb; subst ha; subst hb; exact e
      | succ i => exact hs i a b (by simpa using ha) (by simpa using hb)

theorem nodup_get {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  have p := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact absurd e (p i j hi hj c)
  · exact c
  · exact absurd e.symm (p j i hj hi c)

/-- The lift for any total voltage that is a unit modulo m. -/
theorem lift_unit (hk : 2 ≤ k) {t : Board k} (ht : Small t) {l : List (QV k)} {v : Int}
    (h : QCycle t l v) (r : Nat) (hr : ((r:Int) * v) % ((k+1 : Nat):Int) = 1 % ((k+1 : Nat):Int)) :
    ∃ w : Fin ((k+1) * l.length) → Board (k+1), IsBalanced w ∧ ShiftInvariant w (twist (big t)) := by
  obtain ⟨hne, a, b, tr, cl, rfl⟩ := h.closed
  obtain ⟨s, hs, st⟩ := tr.fn
  have d0 : 0 < l.length := List.length_pos_iff.2 hne
  let q : Nat → QV k := fun n => l[n % l.length]'(Nat.mod_lt _ d0)
  let s' : Nat → Int := fun n => if n % l.length = l.length - 1 then b else s (n % l.length)
  have stp (n : Nat) : Step t (q n) (q (n+1)) (s' n) := by
    have hn := Nat.mod_lt n d0
    by_cases e : n % l.length = l.length - 1
    · have e2 : (n+1) % l.length = 0 := by
        rw [Nat.add_mod, e]
        by_cases one : l.length = 1
        · rw [one]
        · rw [Nat.mod_eq_of_lt (show 1 < l.length by omega), Nat.sub_add_cancel d0, Nat.mod_self]
      simp only [q, s', e, e2, if_true]
      rw [List.getLast_eq_getElem, List.head_eq_getElem] at cl
      exact cl
    · have e2 : (n+1) % l.length = n % l.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < l.length by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [q, s', e, e2, if_false]
      exact st _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  have tot : sum s' l.length = a + b := by
    have pre (n : Nat) (hn : n ≤ l.length - 1) : sum s' n = sum s n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have e : n % l.length = n := Nat.mod_eq_of_lt (by omega)
        have e2 : n ≠ l.length - 1 := by omega
        simp only [sum]; rw [ih (by omega)]; simp [s', e, e2]
    obtain ⟨n, hn⟩ : ∃ n, l.length = n+1 := ⟨l.length - 1, by omega⟩
    have hl : s' n = b := by
      have : n % l.length = l.length - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [s', this]
    rw [hn, sum, hl, pre n (by omega), ← hs, hn]; rfl
  let c : Nat → Fin (k+1) := fun n => Classical.choose (step_edge ht (stp n))
  refine voltLift (d := l.length) (big t) (by omega) (big_markers ht) (big_order ht) d0
    (fun n => rep (q n)) c s' ?_ ?_ ?_ ?_ ?_ r (by rw [tot]; exact hr)
  · intro n; simp [q]
  · intro n; simp [s']
  · intro x
    obtain ⟨p, z, e⟩ := rep_cover ht x
    obtain ⟨i, hi, hp⟩ := List.getElem_of_mem (h.cover p)
    refine ⟨i, hi, z, ?_⟩
    have : q i = p := by simp only [q, Nat.mod_eq_of_lt hi]; exact hp
    change spin t z (rep (q i)) = x
    rw [this]; exact e
  · intro i j z hi hj e
    have e1 := (rep_unique ht (q i) (q j) z e).1
    simp only [q, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e1
    exact nodup_get h.nodup hi hj e1
  · intro n; exact Classical.choose_spec (step_edge ht (stp n))

/-- The lift asked for by the construction: total voltage +1 or -1. -/
theorem quotientLift : QuotientLift := by
  intro k hk t ht l v h hv
  rcases hv with rfl | rfl
  · obtain ⟨w, hw⟩ := lift_unit hk ht h 1 (by simp)
    exact ⟨_, w, hw⟩
  · obtain ⟨w, hw⟩ := lift_unit hk ht h k (by
      rw [show ((k:Nat):Int) * (-1) = 1 + ((k+1:Nat):Int) * (-1) by omega, Int.add_mul_emod_self_left])
    exact ⟨_, w, hw⟩
#print axioms quotientLift
#print axioms edge_step
#print axioms rep_unique
#print axioms rep_cover
end P63.Q

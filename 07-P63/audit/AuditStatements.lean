import Final
/-! Independent audit of the exported statements (worker 6). Each `example` restates the claim with
every project definition written out, so that nothing in it depends on names from the development
except `iter` (iteration) and `fact` (factorial), whose meaning is checked first. -/
open P63
example : (List.range 7).map fact = [1,1,2,6,24,120,720] := by decide
example {α : Type} (F : α → α) (x : α) : iter F 0 x = x ∧ ∀ k, iter F (k+1) x = F (iter F k x) := ⟨rfl, fun _ => rfl⟩

/-- Theorem 1 (existence iff n ≠ 4), all definitions unfolded. -/
example : ∀ n, 3 ≤ n → ((∃ L, ∃ (w : Fin L → Fin n → Fin n) (c : Fin L → Fin n),
    (3 ≤ L ∧ (∀ i, (∀ a b, w i a = w i b → a = b) ∧ ∀ b, ∃ a, w i a = b) ∧
     (∀ i j, w i = w j → i = j) ∧
     (∀ x : Fin n → Fin n, ((∀ a b, x a = x b → a = b) ∧ ∀ b, ∃ a, x a = b) → ∃ i, w i = x) ∧
     (∀ i : Fin L, (c i).val ≠ 0 ∧ ∀ z : Fin n, z.val = 0 →
        w ⟨(i.val+1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ z = w i (c i) ∧
        w ⟨(i.val+1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ (c i) = w i z ∧
        ∀ k, k ≠ z → k ≠ c i →
          w ⟨(i.val+1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ k = w i k)) ∧
    ∀ a b : Fin n, a.val ≠ 0 → b.val ≠ 0 →
      (List.finRange L).countP (fun i => decide (c i = a)) =
      (List.finRange L).countP (fun i => decide (c i = b))) ↔ n ≠ 4) := by
  intro n hn
  refine Iff.trans ⟨?_, ?_⟩ (answer n hn)
  · rintro ⟨L, w, c, ⟨h1, h2, h3, h4, h5⟩, h6⟩; exact ⟨L, w, c, ⟨h1, h2, h3, h4, h5⟩, h6⟩
  · rintro ⟨L, w, c, h, h6⟩; exact ⟨L, w, c, ⟨h.long, h.bijective, h.distinct, h.complete, h.step⟩, h6⟩

/-- Theorem 3 from n = 6 on: the parts prove slightly more than the exported statement. -/
theorem auditSymmetry_six : ∀ n, 6 ≤ n → ∀ t : Star.Board (n - 1), Admissible t →
    ((∃ L, ∃ v : Fin L → Star.Board (n - 1), IsHamCycle v ∧ EdgeInvariant v (twist t)) ↔
      sign t = (-1) ^ (n - 2)) := by
  intro n hn t ht
  rw [sign_iff, show n - 2 = n - 1 - 1 by omega]
  constructor
  · rintro ⟨L, v, hv, hi⟩; exact (Q.necessity_general (by omega) ht hv hi).1
  · intro hp
    obtain ⟨L, v, hv, hs⟩ := D.sufficiency_six (n - 1) (by omega) t ht hp
    exact ⟨L, v, hv.1, hs.edgeInvariant⟩

/-- Controls: the sign takes both values, and a transposition is odd. -/
example : Original.sgn (n := 3) (fun i => i) = 1 := by decide
example : Original.sgn (n := 3) (fun i => if i = 1 then 2 else if i = 2 then 1 else 0) = -1 := by decide
/-- The forward map is 0, 1→2→3→4→1 for five positions. -/
example : (List.finRange 5).map (Original.forward (n := 5)) = [0,2,3,4,1] := by decide
#print axioms auditSymmetry_six
#print axioms answer
#print axioms prescribedAnswer
#print axioms symmetricAnswer

/-! The exported version for n ≥ 6, and the constants the final theorems really use. -/
#check @P63.prescribedSymmetry_six
#print axioms P63.prescribedSymmetry_six

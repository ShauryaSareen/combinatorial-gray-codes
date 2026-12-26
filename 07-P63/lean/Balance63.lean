import Lift63
namespace P63.Q
open Star
variable {m L : Nat}

theorem edge_color (x y : Board m) (i j : Fin m) (h : Edge x y i) (h' : Edge x y j) : i = j := by
  have e : y.atPos (swap i none) = y.atPos (swap j none) := (h none).trans (h' none).symm
  exact Option.some.inj (y.inj _ _ e)

theorem plus_succ (i : Fin L) (s : Nat) : plus (succ i) s = succ (plus i s) := by
  apply Fin.ext; simp only [plus, succ, Nat.mod_add_mod]; congr 1; omega
theorem plus_zero (i : Fin L) : plus i 0 = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem plus_plus (i : Fin L) (s t : Nat) : plus (plus i s) t = plus i (s+t) := by
  apply Fin.ext; simp only [plus, Nat.mod_add_mod]; congr 1; omega
theorem plus_full (i : Fin L) : plus i L = i := by
  apply Fin.ext; simp only [plus, Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.isLt
theorem plus_inj (s : Nat) (i j : Fin L) (h : plus i s = plus j s) : i = j := by
  have hL : 0 < L := by have := i.isLt; omega
  have e := congrArg (fun a => plus a (L - s % L)) h
  simp only [plus_plus] at e
  have k (a : Fin L) : plus a (s + (L - s % L)) = a := by
    apply Fin.ext; simp only [plus]
    have h1 := Nat.div_add_mod s L
    have h2 := Nat.mod_lt s hL
    have : a.val + (s + (L - s % L)) = a.val + L * (s / L + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt a.isLt
  rwa [k, k] at e

theorem perm_of {α : Type} [BEq α] [LawfulBEq α] {l l' : List α} (h : l.Nodup) (h' : l'.Nodup)
    (e : ∀ a, a ∈ l ↔ a ∈ l') : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  have h1 := List.nodup_iff_count.1 h a
  have h2 := List.nodup_iff_count.1 h' a
  by_cases m : a ∈ l
  · have := List.count_pos_iff.2 m
    have := List.count_pos_iff.2 ((e a).1 m)
    omega
  · rw [List.count_eq_zero.2 m, List.count_eq_zero.2 (fun q => m ((e a).2 q))]

theorem nodup_fin (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj h e
  simp only [List.getElem_finRange, Fin.ext_iff] at e
  change i = j at e
  omega

theorem count_perm (s : Nat) (p : Fin L → Bool) :
    (List.finRange L).countP (fun i => p (plus i s)) = (List.finRange L).countP p := by
  have e : (List.finRange L).countP (fun i => p (plus i s)) =
      ((List.finRange L).map (fun i => plus i s)).countP p := by
    rw [List.countP_map]; rfl
  rw [e]
  apply List.Perm.countP_eq
  apply perm_of
  · rw [List.Nodup, List.pairwise_map]
    exact (nodup_fin L).imp (fun h e => h (plus_inj s _ _ e))
  · exact nodup_fin L

  · intro a
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    have hL : 0 < L := by have := a.isLt; omega
    refine ⟨plus a (L - s % L), ?_⟩
    apply plus_inj (L - s % L)
    rw [plus_plus, plus_plus]
    have h2 := Nat.mod_lt s hL
    apply Fin.ext; simp only [plus]
    have h1 := Nat.div_add_mod s L
    have : a.val + (L - s % L + (s + (L - s % L))) = (a.val + (L - s % L)) + L * (s / L + 1) := by
      rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left]

/-- A Hamilton cycle that a leaf rotation combined with a relabeling shifts along itself
is balanced. No parity or fixed-letter hypothesis is needed. -/
theorem shift_balanced (t : Board m) (v : Fin L → Board m) (h : IsHamCycle v)
    (hs : ShiftInvariant v (twist t)) : IsBalanced v := by
  obtain ⟨s, hs⟩ := hs
  let c : Fin L → Fin m := fun i => Classical.choose (h.adj i)
  have hc : Colors v c := fun i => Classical.choose_spec (h.adj i)
  have hstep (i : Fin L) : c (plus i s) = succ (c i) := by
    have a := twist_edge t _ _ _ (hc i)
    rw [hs, hs, plus_succ] at a
    exact edge_color _ _ _ _ (hc _) a
  have hu (a : Fin m) : uses c (succ a) = uses c a := by
    unfold uses
    rw [← count_perm s]
    apply List.countP_congr
    intro i _
    simp only [hstep, decide_eq_true_eq]
    exact ⟨fun e => Option.some.inj ((turn m).inj (some _) (some _) (congrArg some e)), fun e => by rw [e]⟩
  have hn (n : Nat) (a : Fin m) : uses c (iter succ n a) = uses c a := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iter, hu, ih]
  refine ⟨h, c, hc, ?_⟩
  intro a b
  have hb := b.isLt
  have ha := a.isLt
  have e : iter succ (m - a.val + b.val) a = b := by
    apply Fin.ext; rw [iter_succ_val]
    have : a.val + (m - a.val + b.val) = b.val + m := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hb
  rw [← e, hn]
end P63.Q

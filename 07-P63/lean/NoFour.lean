import Walks
import Root

/-! n = 4. The recursive search `Four.go` is complete for balanced Hamilton cycles
from every starting vertex, so none exists. -/
namespace P63.Small
open Star

/-- Radix-4 code, center least significant. -/
def E3 (x : Board 3) : Nat :=
  rank (x.atPos none) + 4 * rank (x.atPos (some 0)) + 16 * rank (x.atPos (some 1)) +
    64 * rank (x.atPos (some 2))

theorem fin3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

theorem E3_inj (x y : Board 3) (h : E3 x = E3 y) : x = y := by
  have a (z : Board 3) (s) := rank_lt (z.atPos s)
  have x0 := a x none; have x1 := a x (some 0); have x2 := a x (some 1); have x3 := a x (some 2)
  have y0 := a y none; have y1 := a y (some 0); have y2 := a y (some 1); have y3 := a y (some 2)
  unfold E3 at h
  apply Board.ext
  intro s
  apply rank_inj
  cases s with
  | none => omega
  | some i =>
    revert i
    apply fin3 <;> omega

theorem E3_step (i : Fin 3) (x : Board 3) : E3 (after i x) = StarSmall.flip 4 (E3 x) (i.val + 1) := by
  have a (s) := rank_lt (x.atPos s)
  have x0 := a none; have x1 := a (some 0); have x2 := a (some 1); have x3 := a (some 2)
  revert i
  apply fin3 <;> simp [E3, after, swap, StarSmall.flip] <;> omega

/-- A Hamilton path of the 24 vertices (not balanced), used only to count them. -/
def word24 : List (Fin 3) :=
  [0,1,0,1,0,2,0,1,0,1,2,1,0,1,0,1,2,1,0,1,0,1,2,0]
def all24 : List (Board 3) := trace (one 3) word24

theorem codes24 : all24.map E3 = codes 4 (E3 (one 3)) (word24.map fun i => i.val + 1) :=
  (codes_trace E3_step word24 (one 3)).1.symm

theorem all24_nodup : all24.Nodup := by
  have h : (all24.map E3).Nodup := by rw [codes24]; decide +kernel
  exact List.Pairwise.of_map E3 (fun _ _ ne e => ne (congrArg E3 e)) h

theorem all24_length : all24.length = 24 := rfl

theorem full24 : full (fun u => (codes 4 (E3 (one 3)) (word24.map fun i => i.val + 1)).contains u)
    4 4 [] 1 0 = true := by decide +kernel

theorem mem_all24 (x : Board 3) : x ∈ all24 := by
  have lt (s) := rank_lt (x.atPos s)
  have ne {s t} (h : s ≠ t) := rank_ne x h
  have h := full_step (full_step (full_step (full_step full24
    (lt none) (by simp)) (lt (some 0)) (by simp [ne])) (lt (some 1)) (by simp [ne]))
    (lt (some 2)) (by simp [ne])
  have := List.contains_iff_mem.1 h
  rw [← codes24] at this
  obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  have e : E3 y = E3 x := by rw [e]; unfold E3; omega
  exact E3_inj _ _ e ▸ hy

theorem length24 {L : Nat} {v : Fin L → Board 3} (h : IsHamCycle v) : L = 24 := by
  have nd : ((List.finRange L).map v).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj ij e
    simp only [List.getElem_map, List.getElem_finRange] at e
    have := congrArg Fin.val (h.inj _ _ e)
    simp at this
    omega
  have a := length_le _ all24 nd (fun x _ => mem_all24 x)
  have b := length_le all24 _ all24_nodup (fun x _ => by
    obtain ⟨i, hi⟩ := h.onto x
    exact List.mem_map.2 ⟨i, List.mem_finRange i, hi⟩)
  simp only [List.length_map, List.length_finRange, all24_length] at a b
  omega

def goAt (x : Board 3) (t i j k S : Nat) : Bool :=
  Four.go t (rank (x.atPos none)) (rank (x.atPos (some 0))) (rank (x.atPos (some 1)))
    (rank (x.atPos (some 2))) i j k S

/-- Completeness: every admissible closed continuation makes the search succeed. -/
theorem go_complete : ∀ (l : List (Fin 3)) (x : Board 3) (S i j k : Nat),
    final x l = one 3 → (trace x l).Nodup → (∀ y ∈ trace x l, (S >>> E3 y) % 2 = 0) →
    l.countP (· = 0) ≤ i → l.countP (· = 1) ≤ j → l.countP (· = 2) ≤ k →
    goAt x l.length i j k S = true
  | [], x, S, i, j, k, hf, _, _, _, _, _ => by
    have : x = one 3 := hf
    subst this
    rfl
  | a :: l, x, S, i, j, k, hf, nd, un, hi, hj, hk => by
    have hx : (S >>> E3 x) % 2 = 0 := un x (by simp [trace])
    have nd' := List.nodup_cons.1 nd
    have rec' := fun i' j' k' => go_complete l (after a x) (S + (1 <<< E3 x)) i' j' k' hf nd'.2
      (by
        intro y hy
        refine (bit_add hx _).2 ⟨fun e => nd'.1 (E3_inj _ _ e ▸ hy), un y (by simp [trace, hy])⟩)
    have ne : ((S >>> (rank (x.atPos none) + 4 * rank (x.atPos (some 0)) +
        16 * rank (x.atPos (some 1)) + 64 * rank (x.atPos (some 2)))) % 2 == 1) = false := by
      have : (S >>> (rank (x.atPos none) + 4 * rank (x.atPos (some 0)) +
        16 * rank (x.atPos (some 1)) + 64 * rank (x.atPos (some 2)))) % 2 = 0 := hx
      rw [this]; rfl
    unfold goAt
    rw [List.length_cons, Four.go]
    simp only [ne, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
    clear nd un nd' hf
    revert hi hj hk rec'
    revert a
    refine fin3 _ ?_ ?_ ?_
    · intro hi hj hk rec'
      simp at hi hj hk
      exact Or.inl (Or.inl ⟨by omega, rec' (i-1) j k (by omega) (by omega) (by omega)⟩)
    · intro hi hj hk rec'
      simp at hi hj hk
      exact Or.inl (Or.inr ⟨by omega, rec' i (j-1) k (by omega) (by omega) (by omega)⟩)
    · intro hi hj hk rec'
      simp at hi hj hk
      exact Or.inr ⟨by omega, rec' i j (k-1) (by omega) (by omega) (by omega)⟩

theorem inv_mul {m : Nat} (x : Board m) : mul (inv x) x = one m := by
  apply Board.ext
  intro a
  exact x.inj _ _ (Classical.choose_spec (x.onto (x.atPos a)))

theorem mul_left_inj {m : Nat} (t : Board m) {x y : Board m} (h : mul t x = mul t y) : x = y := by
  apply Board.ext
  intro a
  exact t.inj _ _ (congrArg (fun z : Board m => z.atPos a) h)

theorem uses_sum (l : List (Fin 3)) :
    l.countP (· = 0) + l.countP (· = 1) + l.countP (· = 2) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    revert a
    apply fin3 <;> simp <;> omega

theorem range24 : (List.finRange 24).map Fin.val = List.range' 0 24 := by decide

/-- No balanced Hamilton cycle on the star graph of four letters, of any length,
from any start and with any color function. -/
theorem no_four : ¬ ∃ L, ∃ v : Fin L → Board 3, IsBalanced v := by
  rintro ⟨L, v, ham, c, col, bal⟩
  obtain rfl := length24 ham
  let C : Nat → Fin 3 := fun t => c ⟨t % 24, Nat.mod_lt _ (by decide)⟩
  let V : Nat → Board 3 := fun t => mul (inv (v 0)) (v ⟨t % 24, Nat.mod_lt _ (by decide)⟩)
  have V0 : V 0 = one 3 := inv_mul (v 0)
  have hw : ∀ t, walk (one 3) C t = V t := by
    intro t
    induction t with
    | zero => exact V0.symm
    | succ t ih =>
      have e := edge_iff.1 (col ⟨t % 24, Nat.mod_lt _ (by decide)⟩)
      have s : succ (⟨t % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) =
          ⟨(t + 1) % 24, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext; simp only [succ]; omega
      rw [s] at e
      show after (C t) (walk (one 3) C t) = mul _ _
      rw [ih, e]
      rfl
  have tw := trace_walk (one 3) C 24 0
  have cnt (a : Fin 3) : ((List.range' 0 24).map C).countP (· = a) = uses c a := by
    rw [← range24, List.map_map, List.countP_map]
    unfold uses
    congr 1
    funext i
    simp only [Function.comp, C, Nat.mod_eq_of_lt i.isLt]
  have sum := uses_sum ((List.range' 0 24).map C)
  simp only [cnt, List.length_map, List.length_range'] at sum
  have b1 := bal 0 1
  have b2 := bal 0 2
  have hgo := go_complete ((List.range' 0 24).map C) (one 3) 0 8 8 8
    (by
      exact tw.2.trans ((hw (0 + 24)).trans V0))
    (by
      have h := tw.1
      rw [hw 0, V0] at h
      rw [h, List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj ij e
      simp only [List.length_map, List.length_range'] at hi hj
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, hw] at e
      have := congrArg Fin.val (ham.inj _ _ (mul_left_inj _ e))
      simp only at this
      omega)
    (by simp)
    (by rw [cnt]; omega) (by rw [cnt]; omega) (by rw [cnt]; omega)
  rw [List.length_map, List.length_range'] at hgo
  have : goAt (one 3) 24 8 8 8 0 = false := Four.allStarts
  rw [this] at hgo
  cases hgo

#print axioms no_four
end P63.Small

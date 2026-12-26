import Walks
import Group

/-! n = 3, 5, 6. The arithmetic certificates of `Small.lean` give balanced Hamilton
cycles on the concrete graph; for n = 5, 6 with a color-transitive symmetry of order n-1. -/
namespace P63.Small
open Star
variable {m L : Nat}
set_option maxRecDepth 20000

/-- If the twist carries the start to the vertex `s` steps later and advances every
color, it shifts the whole walk by `s`. -/
theorem shifted {C : Nat → Fin m} {x t : Board m} {s : Nat}
    (start : ∀ a, (walk x C s).atPos ((turn m).atPos a) = t.atPos (x.atPos a))
    (col : ∀ r, C (r + s) = succ (C r)) (r : Nat) :
    twist t (walk x C r) = walk x C (r + s) := by
  induction r with
  | zero =>
    apply Board.ext
    intro b
    obtain ⟨a, rfl⟩ := (turn m).onto b
    rw [Nat.zero_add, start]
    exact move_apply _ _ _ _
  | succ r ih =>
    have h := edge_iff.1 (twist_edge (t := t) (edge_after (C r) (walk x C r)))
    rw [ih, ← col] at h
    rw [show r + 1 + s = r + s + 1 by omega]
    exact h

theorem shiftInvariant {C : Nat → Fin m} {x t : Board m} {s : Nat}
    (per : ∀ r, walk x C (r + L) = walk x C r)
    (start : ∀ a, (walk x C s).atPos ((turn m).atPos a) = t.atPos (x.atPos a))
    (col : ∀ r, C (r + s) = succ (C r)) :
    ShiftInvariant (fun i : Fin L => walk x C i.val) (twist t) :=
  ⟨s, fun i => (shifted start col i.val).trans (walk_mod per (i.val + s)).symm⟩

/-- Color of step `t`: the block word translated by `s` in every further block. -/
def color (m : Nat) (h : 0 < m) (seed : List Nat) (d s t : Nat) : Fin m :=
  ⟨(seed.getD (t % d) 1 - 1 + t / d * s) % m, Nat.mod_lt _ h⟩

theorem color_add {h : 0 < m} {seed : List Nat} {d s : Nat} (hd : 0 < d) (t q : Nat) :
    (color m h seed d s (t + d * q)).val = ((color m h seed d s t).val + q * s) % m := by
  simp only [color, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd, Nat.add_mul,
    Nat.mod_add_mod, Nat.add_assoc]

/-! ### 3 letters -/

/-- Radix-3 code, center least significant. -/
def E2 (x : Board 2) : Nat :=
  rank (x.atPos none) + 3 * rank (x.atPos (some 0)) + 9 * rank (x.atPos (some 1))

theorem fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

theorem E2_inj (x y : Board 2) (h : E2 x = E2 y) : x = y := by
  have a (z : Board 2) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1)
  have yn := a y none; have y0 := a y (some 0); have y1 := a y (some 1)
  unfold E2 at h
  apply Board.ext
  intro s
  apply rank_inj
  cases s with
  | none => omega
  | some i =>
    revert i
    apply fin2 <;> omega

theorem E2_step (i : Fin 2) (x : Board 2) :
    E2 (after i x) = StarSmall.flip 3 (E2 x) (i.val + 1) := by
  have a (z : Board 2) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1)
  revert i
  refine fin2 _ ?_ ?_
  · show _ = StarSmall.flip 3 (E2 x) 1
    simp [E2, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 3 (E2 x) 2
    simp [E2, after, swap, StarSmall.flip]
    omega

theorem E2_one : E2 (one 2) = 21 := rfl

theorem E2_full {S : Nat} (cov : full (fun u => S.testBit u) 3 3 [] 1 0 = true)
    (x : Board 2) : S.testBit (E2 x) = true := by
  have lt (s) := rank_lt (x.atPos s)
  have ne {s t} (h : s ≠ t) := rank_ne x h
  have h := full_step (full_step (full_step cov (lt none) (by simp))
    (lt (some 0)) (by simp [ne]))
    (lt (some 1)) (by simp [ne])
  have e : E2 x = _ := (show E2 x = rank (x.atPos none) + 3 * rank (x.atPos (some 0)) + 9 * rank (x.atPos (some 1)) from rfl)
  rw [e]
  simpa [Nat.add_assoc] using h

def c2 : Nat → Fin 2 := color 2 (by decide) [1, 2, 1] 3 1

theorem three : ∃ L, ∃ v : Fin L → Board 2, IsBalanced v := by
  have h := certified (L := 6) E2 E2_inj E2_step (one 2) c2 (by decide)
    (fun t => Fin.ext (by
      have : (c2 (t + 6)).val = ((c2 t).val + 2 * 1) % 2 := color_add (by decide) t 2
      have lt := (c2 t).isLt
      omega))
    [1, 2, 1, 2, 1, 2] (by decide +kernel) (e := 3003) (by decide +kernel)
    (E2_full (by decide +kernel))
  exact ⟨6, _, h.1, _, h.2.1, by decide +kernel⟩
#print axioms three

/-! ### 5 letters -/

/-- Radix-5 code, center least significant. -/
def E4 (x : Board 4) : Nat :=
  rank (x.atPos none) + 5 * rank (x.atPos (some 0)) + 25 * rank (x.atPos (some 1)) + 125 * rank (x.atPos (some 2)) + 625 * rank (x.atPos (some 3))

theorem fin4 (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

theorem E4_inj (x y : Board 4) (h : E4 x = E4 y) : x = y := by
  have a (z : Board 4) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1); have x2 := a x (some 2); have x3 := a x (some 3)
  have yn := a y none; have y0 := a y (some 0); have y1 := a y (some 1); have y2 := a y (some 2); have y3 := a y (some 3)
  unfold E4 at h
  apply Board.ext
  intro s
  apply rank_inj
  cases s with
  | none => omega
  | some i =>
    revert i
    apply fin4 <;> omega

theorem E4_step (i : Fin 4) (x : Board 4) :
    E4 (after i x) = StarSmall.flip 5 (E4 x) (i.val + 1) := by
  have a (z : Board 4) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1); have x2 := a x (some 2); have x3 := a x (some 3)
  revert i
  refine fin4 _ ?_ ?_ ?_ ?_
  · show _ = StarSmall.flip 5 (E4 x) 1
    simp [E4, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 5 (E4 x) 2
    simp [E4, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 5 (E4 x) 3
    simp [E4, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 5 (E4 x) 4
    simp [E4, after, swap, StarSmall.flip]
    omega

theorem E4_one : E4 (one 4) = 2930 := rfl

theorem E4_full {S : Nat} (cov : full (fun u => S.testBit u) 5 5 [] 1 0 = true)
    (x : Board 4) : S.testBit (E4 x) = true := by
  have lt (s) := rank_lt (x.atPos s)
  have ne {s t} (h : s ≠ t) := rank_ne x h
  have h := full_step (full_step (full_step (full_step (full_step cov (lt none) (by simp))
    (lt (some 0)) (by simp [ne]))
    (lt (some 1)) (by simp [ne]))
    (lt (some 2)) (by simp [ne]))
    (lt (some 3)) (by simp [ne])
  have e : E4 x = _ := (show E4 x = rank (x.atPos none) + 5 * rank (x.atPos (some 0)) + 25 * rank (x.atPos (some 1)) + 125 * rank (x.atPos (some 2)) + 625 * rank (x.atPos (some 3)) from rfl)
  rw [e]
  simpa [Nat.add_assoc] using h

def c4 : Nat → Fin 4 := color 4 (by decide) StarSmall.seed5 30 1

theorem c4_add (t q : Nat) : (c4 (t + 30 * q)).val = ((c4 t).val + q * 1) % 4 :=
  color_add (by decide) t q

theorem c4_period (t : Nat) : c4 (t + 120) = c4 t := by
  apply Fin.ext
  have : (c4 (t + 120)).val = ((c4 t).val + 4 * 1) % 4 := c4_add t 4
  have lt := (c4 t).isLt
  omega

theorem c4_shift (t : Nat) : c4 (t + 30) = succ (c4 t) := by
  apply Fin.ext
  have : (c4 (t + 30)).val = ((c4 t).val + 1 * 1) % 4 := c4_add t 1
  simp only [succ]
  omega

theorem c4_uses : ∀ a : Fin 4, uses (fun i : Fin 120 => c4 i.val) a = 30 := by
  decide +kernel

/-- The cycle on 5 letters. -/
def v4 (i : Fin 120) : Board 4 := walk (one 4) c4 i.val

theorem v4_cert : IsHamCycle v4 ∧ Colors v4 (fun i => c4 i.val) ∧
    ∀ t, walk (one 4) c4 (t + 120) = walk (one 4) c4 t :=
  certified E4 E4_inj E4_step (one 4) c4 (by decide) c4_period
    (StarSmall.develop 4 1 StarSmall.seed5) (by decide +kernel) StarSmall.certificate5
    (E4_full (by decide +kernel))

theorem v4_balanced : IsBalanced v4 :=
  ⟨v4_cert.1, _, v4_cert.2.1, fun a b => by rw [c4_uses, c4_uses]⟩

/-- Letter permutation of the symmetry. -/
def t4 : Board 4 := after 0 (one 4)

theorem t4_admissible : Admissible t4 :=
  ⟨⟨some 1, some 2, by decide, by decide, by decide⟩, Board.ext fun a => by
    cases a with
    | none => rfl
    | some i => revert i; apply fin4 <;> rfl⟩

theorem v4_shift : ShiftInvariant v4 (twist t4) :=
  shiftInvariant (s := 30) v4_cert.2.2 (fun a => by
    cases a with
    | none => decide +kernel
    | some i => revert i; apply fin4 <;> decide +kernel) c4_shift

theorem five : ∃ L, ∃ v : Fin L → Board 4, IsBalanced v ∧ ColorTransitive v :=
  ⟨120, v4, v4_balanced, t4_admissible.colorTransitive (by decide) v4_shift⟩
#print axioms five

/-! ### 6 letters -/

/-- Radix-6 code, center least significant. -/
def E5 (x : Board 5) : Nat :=
  rank (x.atPos none) + 6 * rank (x.atPos (some 0)) + 36 * rank (x.atPos (some 1)) + 216 * rank (x.atPos (some 2)) + 1296 * rank (x.atPos (some 3)) + 7776 * rank (x.atPos (some 4))

theorem fin5 (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

theorem E5_inj (x y : Board 5) (h : E5 x = E5 y) : x = y := by
  have a (z : Board 5) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1); have x2 := a x (some 2); have x3 := a x (some 3); have x4 := a x (some 4)
  have yn := a y none; have y0 := a y (some 0); have y1 := a y (some 1); have y2 := a y (some 2); have y3 := a y (some 3); have y4 := a y (some 4)
  unfold E5 at h
  apply Board.ext
  intro s
  apply rank_inj
  cases s with
  | none => omega
  | some i =>
    revert i
    apply fin5 <;> omega

theorem E5_step (i : Fin 5) (x : Board 5) :
    E5 (after i x) = StarSmall.flip 6 (E5 x) (i.val + 1) := by
  have a (z : Board 5) (s) := rank_lt (z.atPos s)
  have xn := a x none; have x0 := a x (some 0); have x1 := a x (some 1); have x2 := a x (some 2); have x3 := a x (some 3); have x4 := a x (some 4)
  revert i
  refine fin5 _ ?_ ?_ ?_ ?_ ?_
  · show _ = StarSmall.flip 6 (E5 x) 1
    simp [E5, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 6 (E5 x) 2
    simp [E5, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 6 (E5 x) 3
    simp [E5, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 6 (E5 x) 4
    simp [E5, after, swap, StarSmall.flip]
    omega
  · show _ = StarSmall.flip 6 (E5 x) 5
    simp [E5, after, swap, StarSmall.flip]
    omega

theorem E5_one : E5 (one 5) = 44790 := rfl

theorem E5_full {S : Nat} (cov : full (fun u => S.testBit u) 6 6 [] 1 0 = true)
    (x : Board 5) : S.testBit (E5 x) = true := by
  have lt (s) := rank_lt (x.atPos s)
  have ne {s t} (h : s ≠ t) := rank_ne x h
  have h := full_step (full_step (full_step (full_step (full_step (full_step cov (lt none) (by simp))
    (lt (some 0)) (by simp [ne]))
    (lt (some 1)) (by simp [ne]))
    (lt (some 2)) (by simp [ne]))
    (lt (some 3)) (by simp [ne]))
    (lt (some 4)) (by simp [ne])
  have e : E5 x = _ := (show E5 x = rank (x.atPos none) + 6 * rank (x.atPos (some 0)) + 36 * rank (x.atPos (some 1)) + 216 * rank (x.atPos (some 2)) + 1296 * rank (x.atPos (some 3)) + 7776 * rank (x.atPos (some 4)) from rfl)
  rw [e]
  simpa [Nat.add_assoc] using h

def c5 : Nat → Fin 5 := color 5 (by decide) StarSmall.seed6 144 3

theorem c5_add (t q : Nat) : (c5 (t + 144 * q)).val = ((c5 t).val + q * 3) % 5 :=
  color_add (by decide) t q

theorem c5_period (t : Nat) : c5 (t + 720) = c5 t := by
  apply Fin.ext
  have : (c5 (t + 720)).val = ((c5 t).val + 5 * 3) % 5 := c5_add t 5
  have lt := (c5 t).isLt
  omega

theorem c5_shift (t : Nat) : c5 (t + 288) = succ (c5 t) := by
  apply Fin.ext
  have : (c5 (t + 288)).val = ((c5 t).val + 2 * 3) % 5 := c5_add t 2
  simp only [succ]
  omega

theorem c5_uses : ∀ a : Fin 5, uses (fun i : Fin 720 => c5 i.val) a = 144 := by
  decide +kernel

/-- The cycle on 6 letters. -/
def v5 (i : Fin 720) : Board 5 := walk (one 5) c5 i.val

theorem v5_cert : IsHamCycle v5 ∧ Colors v5 (fun i => c5 i.val) ∧
    ∀ t, walk (one 5) c5 (t + 720) = walk (one 5) c5 t :=
  certified E5 E5_inj E5_step (one 5) c5 (by decide) c5_period
    (StarSmall.develop 5 3 StarSmall.seed6) (by decide +kernel) StarSmall.certificate6
    (E5_full (by decide +kernel))

theorem v5_balanced : IsBalanced v5 :=
  ⟨v5_cert.1, _, v5_cert.2.1, fun a b => by rw [c5_uses, c5_uses]⟩

/-- Letter permutation of the symmetry. -/
def t5 : Board 5 := one 5

theorem t5_admissible : Admissible t5 :=
  ⟨⟨some 1, some 2, by decide, by decide, by decide⟩, Board.ext fun a => by
    cases a with
    | none => rfl
    | some i => revert i; apply fin5 <;> rfl⟩

theorem v5_shift : ShiftInvariant v5 (twist t5) :=
  shiftInvariant (s := 288) v5_cert.2.2 (fun a => by
    cases a with
    | none => decide +kernel
    | some i => revert i; apply fin5 <;> decide +kernel) c5_shift

theorem six : ∃ L, ∃ v : Fin L → Board 5, IsBalanced v ∧ ColorTransitive v :=
  ⟨720, v5, v5_balanced, t5_admissible.colorTransitive (by decide) v5_shift⟩
#print axioms six
end P63.Small

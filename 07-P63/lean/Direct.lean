import Skeleton
import BoardLace
import QuotientDefs
/-!
# The direct construction on boards

For every relabeling `t` with `Small t` and `parity t = k % 2`, and every `k ≥ 4`
(that is `n = k + 2 ≥ 6`), a quotient cycle of total voltage 1.
-/
namespace P63.D
open Star P63.Q Frame
variable {k : Nat}

/-! ## An index `x` that is not adjacent to its rotated copy -/

def ext4 (hk : 4 ≤ k) (σ τ : Fin 4 → Fin 4) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i) : Board k where
  atPos
    | none => none
    | some i => some (if h : i.val < 4 then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i)
  inj a b h := by
    cases a <;> cases b <;> simp only [Option.some.injEq, reduceCtorEq] at h ⊢
    rename_i i j
    split at h <;> split at h
    · have e : σ ⟨i.val, by assumption⟩ = σ ⟨j.val, by assumption⟩ := Fin.ext (by simpa using congrArg Fin.val h)
      have e := congrArg τ e
      rw [h1, h1] at e
      exact Fin.ext (by simpa using congrArg Fin.val e)
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; simp at this; omega
    · exact h
  onto b := by
    cases b with
    | none => exact ⟨none, rfl⟩
    | some i =>
      by_cases h : i.val < 4
      · refine ⟨some ⟨(τ ⟨i.val, h⟩).val, by omega⟩, ?_⟩
        simp [h2]
      · exact ⟨some i, by simp [h]⟩

def tup {n : Nat} (a b c d : Fin n) : Fin 4 → Fin n := fun i =>
  match i with
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- Four letters can be ordered so that no letter is followed by its image. -/
theorem order_exists : ∀ c0 c1 c2 c3 : Fin 5, ∃ a b c d : Fin 4, ∃ a' b' c' d' : Fin 4,
    ((∀ i, tup a' b' c' d' (tup a b c d i) = i) ∧ (∀ i, tup a b c d (tup a' b' c' d' i) = i)) ∧
    (tup c0 c1 c2 c3 a).val ≠ b.val ∧ (tup c0 c1 c2 c3 b).val ≠ c.val ∧
    (tup c0 c1 c2 c3 c).val ≠ d.val := by
  have key : ∀ c0 c1 c2 c3 : Fin 5, ∃ s ∈ ([(0,1,2,3,0,1,2,3),(3,2,1,0,3,2,1,0),(0,2,1,3,0,2,1,3),
      (1,0,3,2,1,0,3,2),(2,3,0,1,2,3,0,1),(3,1,2,0,3,1,2,0),(0,3,2,1,0,3,2,1),(2,1,0,3,2,1,0,3),
      (1,0,2,3,1,0,2,3),(0,1,3,2,0,1,3,2),(1,3,0,2,2,0,3,1),(2,0,3,1,1,3,0,2),(2,0,1,3,1,2,0,3),(1,2,0,3,2,0,1,3)] :
      List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      ((∀ i, tup s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 (tup s.1 s.2.1 s.2.2.1 s.2.2.2.1 i) = i) ∧
       (∀ i, tup s.1 s.2.1 s.2.2.1 s.2.2.2.1 (tup s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 i) = i)) ∧
      (tup c0 c1 c2 c3 s.1).val ≠ s.2.1.val ∧ (tup c0 c1 c2 c3 s.2.1).val ≠ s.2.2.1.val ∧
      (tup c0 c1 c2 c3 s.2.2.1).val ≠ s.2.2.2.1.val := by decide +kernel
  intro c0 c1 c2 c3
  obtain ⟨s, _, h⟩ := key c0 c1 c2 c3
  exact ⟨_, _, _, _, _, _, _, _, h⟩

theorem exists_x (hk : 4 ≤ k) (t : Board k) : ∃ x : Board k, x.atPos none = none ∧
    ∀ s (h : s < 3), t.atPos (x.atPos (some ⟨s, by omega⟩)) ≠ x.atPos (some ⟨s+1, by omega⟩) := by
  let code : Fin 4 → Fin 5 := fun i => match t.atPos (some ⟨i.val, by omega⟩) with
    | none => 4
    | some j => if h : j.val < 4 then ⟨j.val, by omega⟩ else 4
  have hc : ∀ i j : Fin 4, t.atPos (some ⟨i.val, by omega⟩) = some ⟨j.val, by omega⟩ →
      (code i).val = j.val := by
    intro i j h; simp [code, h]
  have tc : ∀ i, tup (code 0) (code 1) (code 2) (code 3) i = code i := by
    intro i; match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  obtain ⟨a,b,c,d,a',b',c',d',⟨h1,h2⟩,q0,q1,q2⟩ := order_exists (code 0) (code 1) (code 2) (code 3)
  rw [tc] at q0 q1 q2
  refine ⟨ext4 hk _ _ h1 h2, rfl, ?_⟩
  intro s h e
  match s, h, e with
  | 0, _, e => exact q0 (hc a b e)
  | 1, _, e => exact q1 (hc b c e)
  | 2, _, e => exact q2 (hc c d e)

/-! ## The index set and the named vertices -/

abbrev X (k : Nat) := {a : Board k // a.atPos none = none}
theorem X.ext {u v : X k} (h : u.1 = v.1) : u = v := Subtype.ext h

def lst (hk : 4 ≤ k) : Fin k := ⟨k-1, by omega⟩
def fst (hk : 4 ≤ k) : Fin k := ⟨0, by omega⟩
def snd (hk : 4 ≤ k) : Fin k := ⟨1, by omega⟩

/-- D_{j,u} as a board. -/
def dB (j : Fin k) (u : X k) : Board k := mul u.1 (tau j)
theorem dB_at (j : Fin k) (u : X k) : (dB j u).atPos (some j) = none := by simp [dB, u.2]
theorem dB_inj {j : Fin k} {u v : X k} (h : dB j u = dB j v) : u = v :=
  X.ext (mul_right_cancel (x := tau j) h)
/-- Read an index off a board with M in slot j. -/
def rd (j : Fin k) (a : Board k) (h : a.atPos (some j) = none) : X k := ⟨mul a (tau j), by simp [h]⟩
theorem dB_rd (j : Fin k) (a : Board k) (h) : dB j (rd j a h) = a := by
  simp [dB, rd, mul_assoc]
theorem parity_dB (j : Fin k) (u : X k) : parity (dB j u) = (parity u.1 + 1) % 2 := by
  rw [dB, parity_mul, parity_tau]

def vA (u : X k) : QV k := .ord u.1
def vH (u : X k) : QV k := .add u.1 u.2
def vB (t : Board k) (u : X k) : QV k := .ord (g t u.1)
def vD (j : Fin k) (u : X k) : QV k := .ord (dB j u)

noncomputable def par (u : X k) : Bool := decide (parity u.1 = 0)
theorem par_flip {u v : X k} : par v = !par u ↔ parity u.1 ≠ parity v.1 := by
  have := parity_lt u.1; have := parity_lt v.1
  unfold par
  by_cases a : parity u.1 = 0 <;> by_cases b : parity v.1 = 0 <;> simp [a, b] <;> omega

/-- Adjacency in X, read in the layer with M in the last slot. -/
def R (hk : 4 ≤ k) (u v : X k) : Prop := Adj (dB (lst hk) u) (dB (lst hk) v)

theorem R_flip (hk : 4 ≤ k) (u v : X k) (h : R hk u v) : par v = !par u := by
  rw [par_flip]
  have := h.parity_ne
  rw [parity_dB, parity_dB] at this
  omega

/-- The edge of X is the exchange of slots `i` and last. -/
theorem R_form (hk : 4 ≤ k) {u v : X k} (h : R hk u v) :
    ∃ i, i ≠ lst hk ∧ v.1 = mul u.1 (exch (some (lst hk)) (some i)) := by
  obtain ⟨i, e⟩ := h
  rw [edge_iff] at e
  have ne : i ≠ lst hk := by
    rintro rfl
    have := congrArg (fun a => a.atPos (some (lst hk))) e
    simp only [dB_at] at this
    rw [mul_apply, tau_apply, swap_self, dB, mul_apply, tau_apply, swap_none] at this
    exact absurd (u.1.inj _ _ (u.2.trans this)) (by simp)
  refine ⟨i, ne, ?_⟩
  have c := exch_conj (q := tau (lst hk)) (a := none) (b := some i) (c := some (lst hk))
    (d := some i) (by simp) (by simp [swap_other ne])
  rw [← tau_eq_exch, inv_eq (tau_tau _)] at c
  rw [c]
  have e2 := congrArg (fun a => mul a (tau (lst hk))) e
  simp only [dB, mul_assoc, tau_tau, mul_one] at e2
  exact e2

/-! ## The shift g -/
theorem cyc_inv (k : Nat) : inv (cyc k) = cycInv k :=
  inv_eq (Board.ext fun s => by simp [cyc, cycInv, succ_prv])
theorem cyc_none (hk : 4 ≤ k) : (cyc k).atPos none = some (fst hk) := by
  have h : (succ (0 : Fin (k+1))).val = 1 := by rw [succ_val, if_neg (by simp; omega)]; simp
  simp only [cyc, toFin, ofFin, h]; rfl
theorem cyc_some {i j : Fin k} (h : j.val = i.val+1) : (cyc k).atPos (some i) = some j := by
  have h' : (succ i.succ).val = j.val + 1 := by
    rw [succ_val, if_neg (by simp; omega)]; simp [h]
  simp only [cyc, toFin, ofFin, h']; rfl
theorem cyc_last (hk : 4 ≤ k) : (cyc k).atPos (some (lst hk)) = none := by
  have h : (succ (lst hk).succ).val = 0 := by
    rw [succ_val, if_pos (by simp [lst]; omega)]
  simp only [cyc, toFin, ofFin, h]; rfl

theorem cyc_eq (hk : 4 ≤ k) : cyc k = mul (turn k) (tau (lst hk)) := by
  apply Board.ext
  intro s
  cases s with
  | none =>
    rw [cyc_none hk, mul_apply, tau_apply, swap_none, turn_some]
    congr 1; apply Fin.ext; simp [fst, succ, lst, show k-1+1 = k by omega]
  | some i =>
    by_cases h : i = lst hk
    · subst h; rw [cyc_last]; simp
    · have hi : i.val + 1 < k := by
        have := i.isLt
        have : i.val ≠ k-1 := fun e => h (Fin.ext e)
        omega
      rw [cyc_some (j := ⟨i.val+1, hi⟩) rfl, mul_apply, tau_apply, swap_other h, turn_some]
      congr 1; apply Fin.ext; simp [succ, Nat.mod_eq_of_lt hi]
theorem parity_g (hk : 4 ≤ k) {t : Board k} (ht : parity t = k % 2) (a : Board k) :
    parity (g t a) = parity a := by
  have h : mul (g t a) (cyc k) = mul t a := Board.ext fun s => g_cyc t a s
  have h := congrArg parity h
  rw [parity_mul, parity_mul, cyc_eq hk, parity_mul, parity_turn (by omega), parity_tau, ht] at h
  have := parity_lt a; have := parity_lt (g t a)
  omega
theorem g_inj {t a b : Board k} (h : g t a = g t b) : a = b :=
  mul_right_cancel (mul_left_cancel h)
theorem g_first (hk : 4 ≤ k) {t : Board k} (h : Small t) (u : X k) :
    (g t u.1).atPos (some (fst hk)) = none := by
  rw [← cyc_none hk, g_cyc, u.2, h.fix]
theorem g_second (hk : 4 ≤ k) {t : Board k} (h : Small t) (u : X k) :
    (g t (g t u.1)).atPos (some (snd hk)) = none := by
  rw [← cyc_some (i := fst hk) rfl, g_cyc, g_first hk h, h.fix]
theorem gz_zero (t a : Board k) : gz t 0 a = a := by simp [gz, iter]
theorem gz_one (hk : 4 ≤ k) (t a : Board k) : gz t 1 a = g t a := by
  have : (1 : Int) % ((k+1 : Nat) : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [gz, this]; rfl
theorem gz_two (hk : 4 ≤ k) (t a : Board k) : gz t 2 a = g t (g t a) := by
  have : (2 : Int) % ((k+1 : Nat) : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [gz, this]; rfl

theorem R_g (hk : 4 ≤ k) (t : Board k) {u v : X k} (h : R hk u v) : Adj (g t u.1) (g t v.1) := by
  obtain ⟨i, ne, e⟩ := R_form hk h
  have hi : i.val + 1 < k := by
    have := i.isLt
    have : i.val ≠ k-1 := fun e => ne (Fin.ext e)
    omega
  refine ⟨⟨i.val+1, hi⟩, ?_⟩
  rw [edge_iff, e]
  have c := exch_conj (q := inv (cyc k)) (a := none) (b := some ⟨i.val+1, hi⟩)
    (c := some (lst hk)) (d := some i)
    (by rw [← cyc_last hk, inv_apply]) (by rw [← cyc_some (i := i) (j := ⟨i.val+1, hi⟩) rfl, inv_apply])
  rw [inv_inv, cyc_inv, ← tau_eq_exch] at c
  rw [c]
  simp only [g, mul_assoc]
  rw [← cyc_inv, mul_inv, mul_one]

theorem flat {a b : Board k} (h : Adj a b) : Step t (.ord a) (.ord b) 0 := h.elim fun i e => .flat a b i e

theorem data (hk : 4 ≤ k) (t : Board k) :
    Data (Step t) (R hk) par vA vH (vB t) (vD (lst hk)) where
  symm _ _ h := Adj.symm h
  flip := R_flip hk
  ah u := by have := Step.up (t := t) u.1 u.2 0; rwa [gz_zero] at this
  ha u := by have := Step.down (t := t) u.1 u.2 0; rwa [gz_zero] at this
  hb u := by have := Step.down (t := t) u.1 u.2 1; rwa [gz_one hk] at this
  bh u := by have := Step.up (t := t) u.1 u.2 1; rwa [gz_one hk] at this
  ac u := flat ⟨lst hk, edge_iff.2 rfl⟩
  ca u := flat (Adj.symm ⟨lst hk, edge_iff.2 rfl⟩)
  bb _ _ h := flat (R_g hk t h)
  cc _ _ h := flat h
end P63.D

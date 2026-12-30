import Model
/- An alternative packing proof by a ten-state binary automaton.
   The finite transitions, invariants and counts are all checked by Lean. -/
namespace Edits.Packing
inductive Q where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9
  deriving DecidableEq
open Q

def trans : Q → Bool → Q
  | q0, false => q1
  | q0, true => q2
  | q1, false => q1
  | q1, true => q1
  | q2, false => q3
  | q2, true => q4
  | q3, false => q5
  | q3, true => q6
  | q4, false => q1
  | q4, true => q7
  | q5, false => q5
  | q5, true => q8
  | q6, false => q3
  | q6, true => q9
  | q7, false => q5
  | q7, true => q4
  | q8, false => q9
  | q8, true => q9
  | q9, false => q5
  | q9, true => q9

def accept : Q → Bool
  | q1 | q3 | q5 => false
  | _ => true

def run : Q → W → Q
  | q, [] => q
  | q, x::u => run (trans q x) u

def packed (w : W) := accept (run q0 w) = true

noncomputable def N (n : Nat) (q : Q) := num n (fun w => accept (run q w) = true)

theorem recN (n : Nat) (q : Q) :
    N (n+1) q = N n (trans q false) + N n (trans q true) := rfl

theorem baseN (q : Q) : N 0 q = if accept q then 1 else 0 := by
  unfold N
  rw [num_zero]
  rfl

def coeff : Q → Nat
  | q0 => 1
  | q1 => 0
  | q2 => 2
  | q3 => 3
  | q4 => 1
  | q5 => 3
  | q6 => 3
  | q7 => 2
  | q8 => 3
  | q9 => 3

def corr : Q → Nat → Int
  | q0, r => if r = 0 then -1 else if r = 1 then 3 else if r = 2 then 1 else 2
  | q1, r => if r = 0 then 0 else if r = 1 then 0 else if r = 2 then 0 else 0
  | q2, r => if r = 0 then 3 else if r = 1 then 1 else if r = 2 then 2 else -1
  | q3, r => if r = 0 then -3 else if r = 1 then -1 else if r = 2 then -2 else 1
  | q4, r => if r = 0 then 4 else if r = 1 then 3 else if r = 2 then 1 else 2
  | q5, r => if r = 0 then -3 else if r = 1 then -1 else if r = 2 then 3 else 1
  | q6, r => if r = 0 then 2 else if r = 1 then -1 else if r = 2 then -2 else -4
  | q7, r => if r = 0 then 3 else if r = 1 then 1 else if r = 2 then 2 else 4
  | q8, r => if r = 0 then 2 else if r = 1 then 4 else if r = 2 then -2 else -4
  | q9, r => if r = 0 then 2 else if r = 1 then -1 else if r = 2 then -2 else 1

theorem corr_rec (q : Q) (n : Nat) :
    corr (trans q false) (n%4) + corr (trans q true) (n%4) =
    corr q ((n+1)%4) := by
  rw [show (n+1)%4 = (n%4+1)%4 by omega]
  have : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases this with e|e|e|e <;> rw [e] <;> cases q <;> decide

theorem coeff_rec (q : Q) :
    coeff (trans q false) + coeff (trans q true) = coeff q * 2 := by
  cases q <;> decide

theorem count (n : Nat) (hn : 1 ≤ n) (q : Q) :
    5 * (N n q : Int) = ((coeff q * 2^n : Nat) : Int) + corr q (n%4) := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [recN,baseN,baseN]
      cases q <;> decide
    have f := ih (by omega) (trans q false)
    have t := ih (by omega) (trans q true)
    have c : coeff (trans q false) * 2^n + coeff (trans q true) * 2^n =
        coeff q * 2^(n+1) := by
      rw [← Nat.add_mul, coeff_rec, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^n)]
    rw [recN, ← corr_rec, ← c]
    omega

def bonus (k : Nat) := corr q0 (k%4)

theorem packSize (k : Nat) (hk : 2 ≤ k) :
    5 * (num k packed : Int) = ((2^k : Nat) : Int) + bonus k := by
  simpa [N,packed,coeff,bonus] using count k (by omega) q0

theorem run_add (q : Q) (u v : W) : run q (u ++ v) = run (run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => exact ih (trans q b)

theorem dead (w : W) : run q1 w = q1 := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> exact ih

theorem head_one (b : Bool) (u : W) (h : packed (b::u)) : b = true := by
  cases b
  · change accept (run q1 u) = true at h
    rw [dead] at h
    contradiction
  · rfl

theorem end00 (u : W) : ¬ packed (u ++ [false,false]) := by
  unfold packed
  rw [run_add]
  cases run q0 u <;> decide

theorem heavy (w : W) (h : packed w) (e : 2 ≤ w.length) : 2 ≤ w.count true := by
  match w with
  | [] => simp at e
  | b::[] => simp at e
  | b::c::u =>
    have hb := head_one b _ h
    subst b
    cases c with
    | true => simp
    | false =>
      change accept (run q3 u) = true at h
      suffices ∀ q : Q, (q = q3 ∨ q = q5) → accept (run q u) = true → 1 ≤ u.count true by
        have := this q3 (.inl rfl) h
        rw [List.count_cons,List.count_cons]
        change 2 ≤ u.count true + 0 + 1
        omega
      clear h e
      induction u with
      | nil => rintro q (rfl|rfl) <;> decide
      | cons b u ih =>
        cases b
        · rintro q (rfl|rfl) h <;> simpa using ih q5 (.inr rfl) h
        · simp

set_option maxHeartbeats 4000000

-- Pairs of states reachable while reading the shared part at offset 1.
def rel1 : Q → Q → Bool
  | q1, _ | _, q1 => true
  | q2, q0 | q4, q2 | q7, q4 | q4, q7 => true
  | _, _ => false

theorem closed1 (q r : Q) (b : Bool) :
    rel1 q r = true → rel1 (trans q b) (trans r b) = true := by
  cases q <;> cases r <;> cases b <;> decide

-- Pairs of states reachable while reading the shared part at offset 2.
def rel2 : Q → Q → Bool
  | q1, _ | _, q1 => true
  | q3, q0 | q4, q0 | q6, q2 | q7, q2 | q3, q3 | q9, q4 | q5, q3 | q4, q4 | q5, q5 | q6, q6 | q9, q7 | q8, q6 | q7, q7 | q8, q8 | q9, q9 | q9, q3 | q9, q6 => true
  | _, _ => false

theorem closed2 (q r : Q) (b : Bool) :
    rel2 q r = true → rel2 (trans q b) (trans r b) = true := by
  cases q <;> cases r <;> cases b <;> decide

theorem rel1_end (q r : Q) (c : Bool) :
    rel1 q r = true → accept q = true → accept (trans r c) = true → c = true := by
  cases q <;> cases r <;> cases c <;> decide

theorem rel1_zero (q r : Q) :
    rel1 q r = true → trans q false = q1 ∨ trans r false = q1 := by
  cases q <;> cases r <;> decide

theorem shift1 (u : W) (q r : Q) (c : Bool) (h : rel1 q r = true)
    (a : accept (run q u) = true) (b : accept (run r (u ++ [c])) = true) :
    true :: u = u ++ [c] := by
  induction u generalizing q r with
  | nil =>
    have := rel1_end q r c h a b
    simp [this]
  | cons x u ih =>
    change accept (run (trans q x) u) = true at a
    change accept (run (trans r x) (u ++ [c])) = true at b
    cases x
    · rcases rel1_zero q r h with e|e
      · rw [e, dead] at a; contradiction
      · rw [e, dead] at b; contradiction
    · exact congrArg (List.cons true) (ih _ _ (closed1 q r true h) a b)

theorem adjacent (x : Bool) (u : W) (c : Bool) (a : packed (x::u))
    (b : packed (u++[c])) : x::u = u++[c] := by
  have := head_one x u a
  subst x
  exact shift1 u q2 q0 c rfl a b

theorem rel2_end (q r : Q) (c : Bool) :
    rel2 q r = true → accept q = true → accept (trans (trans r c) false) = true → False := by
  cases q <;> cases r <;> cases c <;> decide

theorem shift2 (u : W) (q r : Q) (c : Bool) (h : rel2 q r = true)
    (a : accept (run q u) = true) (b : accept (run r (u ++ [c,false])) = true) : False := by
  induction u generalizing q r with
  | nil => exact rel2_end q r c h a b
  | cons x u ih => exact ih _ _ (closed2 q r x h) a b

theorem twoApart (x y : Bool) (u : W) (c : Bool) (a : packed (x::y::u))
    (b : packed (u++[c,false])) : False :=
  shift2 u (trans (trans q0 x) y) q0 c (by cases x <;> cases y <;> rfl) a b

import Dispatch
import RunOrder
import B002
import B027
import B035
/-! Job 03: the run formulas of Stage 9 interpreted in `DD`.

`flat L` is the Python run list `[o₁,z₁,o₂,z₂,…]`; `RunWords.word L` is its binary word.
`zfirst`, `better`, `eqcyc` are the Python functions of `alln.py` on natural numbers.
The word "starting at zero run s" is the rotation beginning at the LAST 1 of ones-run s. -/
namespace Opus03
open DD RunWords
open DD.Blocks (tag tagStream At)

/-! ## 1. Python functions -/

/-- `[l[(c+j) % len(l)] for j in range(len(l))]` -/
def rotL (c : Nat) (l : List Nat) : List Nat :=
  (List.range l.length).map fun j => l.getD ((c+j) % l.length) 0
/-- `alln.zfirst` -/
def zfirst (l : List Nat) (s : Nat) : List Nat := rotL (2*s+1) l

/-- The loop of `alln.better`: `i` index, `ones` running count, `k` iterations left.
Disjunct 1 is `And(*pre, x!=y, c)` at this index; disjunct 2 carries `x==y` in `pre`. -/
def loop (tail : Prop) : Nat → Nat → Nat → List Nat → List Nat → Prop
  | k+1, i, ones, x::X, y::Y =>
    (x ≠ y ∧ (if i % 2 = 0 then (if ones % 2 = 1 then x > y else x < y)
      else ((x < y ∧ (ones+x) % 2 = 1) ∨ (x > y ∧ (ones+y) % 2 = 0)))) ∨
    (x = y ∧ loop tail k (i+1) (if i % 2 = 1 then ones+x else ones) X Y)
  | _, _, _, _, _ => tail

/-- `alln.better(X,Y,strict,trunc)` -/
def better (strict : Bool) (trunc : Nat) (X Y : List Nat) : Prop :=
  loop (strict = false ∧ X.length = Y.length) (min X.length Y.length - trunc) 0 1 X Y

instance loopDec (t : Prop) [Decidable t] : ∀ k i o X Y, Decidable (loop t k i o X Y)
  | 0, _, _, _, _ => by unfold loop; infer_instance
  | _+1, _, _, [], _ => by unfold loop; infer_instance
  | _+1, _, _, _::_, [] => by unfold loop; infer_instance
  | k+1, i, o, x::X, y::Y => by
    unfold loop
    have := loopDec t k (i+1) (if i % 2 = 1 then o+x else o) X Y
    infer_instance
instance (s : Bool) (t : Nat) (X Y : List Nat) : Decidable (better s t X Y) := by
  unfold better; infer_instance

/-- Lists on which the comparison is meant to be used. -/
structure Valid (n : Nat) (X : List Nat) : Prop where
  pos : Order.Pos X
  ne : X ≠ []
  even : X.length % 2 = 0
  sum : X.sum = n

/-! ## 2. The loop against `runCmpNaive` -/

theorem loop_naive (tail : Prop) : ∀ (X Y : List Nat) (i ones : Nat),
    loop tail (min X.length Y.length) i ones X Y ↔
      (Order.runCmpNaive (ones % 2 == 0) (i % 2 == 1) X Y = .lt ∨
       (Order.runCmpNaive (ones % 2 == 0) (i % 2 == 1) X Y = .eq ∧ tail))
  | [], Y, i, ones => by simp [loop, Order.runCmpNaive]
  | x::X, [], i, ones => by simp [loop, Order.runCmpNaive]
  | x::X, y::Y, i, ones => by
    have ih := loop_naive tail X Y (i+1) (if i % 2 = 1 then ones+x else ones)
    simp only [List.length_cons, Nat.succ_min_succ, loop, Order.runCmpNaive]
    by_cases e : x = y
    · subst e
      simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, if_true]
      rw [ih]
      have a : ((i+1) % 2 == 1) = !(i % 2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · have : (i+1)%2 = 1 := by omega
          simp [h, this]
        · have : (i+1)%2 = 0 := by omega
          simp [h, this]
      have b : ((if i % 2 = 1 then ones+x else ones) % 2 == 0)
          = ((ones % 2 == 0) ^^ ((i % 2 == 1) && (x % 2 == 1))) := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one ones with g | g <;>
        rcases Nat.mod_two_eq_zero_or_one x with f | f <;>
        simp [h, g, f, Nat.add_mod]
      rw [a, b]
    · have e' : ¬ (x = y) := e
      simp only [ne_eq, e, not_false_eq_true, true_and, false_and, or_false, if_false]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one ones with g | g <;>
      rcases Nat.mod_two_eq_zero_or_one x with f | f <;>
      rcases Nat.mod_two_eq_zero_or_one y with f' | f' <;>
      rcases Nat.lt_or_gt_of_ne e with l | l <;>
      simp [h, g, f, f', l, Nat.add_mod, Nat.lt_asymm l]

theorem naive_eq : ∀ (X Y : List Nat) (p b : Bool), Order.Pos X → Order.Pos Y → X.sum = Y.sum →
    Order.runCmpNaive p b X Y = .eq → X = Y
  | [], [], _, _, _, _, _, _ => rfl
  | [], y::Y, _, _, _, hy, s, _ => by
    have := hy y (by simp); simp at s; omega
  | x::X, [], _, _, hx, _, s, _ => by
    have := hx x (by simp); simp at s; omega
  | x::X, y::Y, p, b, hx, hy, s, h => by
    simp only [Order.runCmpNaive] at h
    split at h
    · next e =>
      subst e
      simp only [List.sum_cons] at s
      rw [naive_eq X Y _ _ (fun a m => hx a (List.mem_cons_of_mem _ m))
        (fun a m => hy a (List.mem_cons_of_mem _ m)) (by omega) h]
    · split at h <;> split at h <;> simp at h

theorem naive_self : ∀ (X : List Nat) (p b : Bool), Order.runCmpNaive p b X X = .eq
  | [], _, _ => rfl
  | x::X, p, b => by simp [Order.runCmpNaive, naive_self X]

/-! ## 3. Finite prefixes of streams -/

def pre (x : W) : Nat → List Bool
  | 0 => []
  | n+1 => x 0 :: pre (R x 1) n

theorem pre_length (n : Nat) : ∀ x : W, (pre x n).length = n := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp [pre, ih]

theorem pre_get (n : Nat) : ∀ (x : W) (i : Nat) (h : i < (pre x n).length), (pre x n)[i] = x i := by
  induction n with
  | zero => intro x i h; simp [pre] at h
  | succ n ih =>
    intro x i h
    cases i with
    | zero => rfl
    | succ i => simp [pre, ih, R, Nat.add_comm]

theorem pre_cmp (n : Nat) : ∀ (x y : W) (p : Bool),
    Order.grayCmp p (pre x n) (pre y n) = .lt ↔
      ∃ k, k < n ∧ EqP x y k ∧ x k ≠ y k ∧ (p ^^ P x (k+1)) = false := by
  induction n with
  | zero => intro x y p; simp [pre, Order.grayCmp]
  | succ n ih =>
    intro x y p
    simp only [pre, Order.grayCmp]
    have one : P x 1 = x 0 := by simp [P]
    by_cases h : x 0 = y 0
    · rw [if_pos h, ih]
      constructor
      · rintro ⟨k, l, e, d, q⟩
        refine ⟨1+k, by omega, ?_, d, ?_⟩
        · intro i hi
          cases i with
          | zero => exact h
          | succ i => simpa [R, Nat.add_comm] using e i (by omega)
        · rw [Nat.add_assoc, pa, one, ← Bool.xor_assoc]; exact q
      · rintro ⟨k, l, e, d, q⟩
        cases k with
        | zero => exact absurd h d
        | succ k =>
          refine ⟨k, by omega, e.tail (by omega), by simpa [R, Nat.add_comm] using d, ?_⟩
          rw [show k+1+1 = 1+(k+1) by omega, pa, one, ← Bool.xor_assoc] at q; exact q
    · rw [if_neg h]
      constructor
      · intro t
        have t : x 0 = p := by
          apply Classical.byContradiction; intro c; simp [c] at t
        exact ⟨0, by omega, fun _ g => by omega, h, by rw [one, t]; simp⟩
      · rintro ⟨k, l, e, d, q⟩
        cases k with
        | succ k => exact absurd (e 0 (by omega)) h
        | zero =>
          rw [one] at q
          have : x 0 = p := by revert q; cases p <;> cases x 0 <;> decide
          rw [if_pos this]

/-- `DD.LtG` on period-n streams is the finite Gray comparison of one period. -/
theorem ltG_pre {n : Nat} (hn : 0<n) {x y : W} (px : Per x n) (py : Per y n) :
    x ≺ y ↔ Order.LtG (pre x n) (pre y n) := by
  unfold Order.LtG; rw [pre_cmp]
  constructor
  · rintro ⟨k, f⟩
    refine ⟨k, ?_, f.eq, f.ne, by simpa using f.even⟩
    apply Nat.lt_of_not_ge; intro l
    exact f.ne (congrFun ((f.eq.sub l).all px py hn) k)
  · rintro ⟨k, _, e, d, q⟩; exact ⟨k, e, d, by simpa using q⟩

/-- Periodic stream of a list. -/
def strm {n : Nat} (hn : 0<n) (l : List Bool) : W := stream hn (toWord n l)

theorem pre_strm {n : Nat} (hn : 0<n) {l : List Bool} (h : l.length = n) : pre (strm hn l) n = l := by
  apply List.ext_getElem (by rw [pre_length, h])
  intro i a b
  rw [pre_get]
  have : i < n := by omega
  simp [strm, stream, toWord, Nat.mod_eq_of_lt this, List.getD_eq_getElem?_getD, b]

theorem strm_ltG {n : Nat} (hn : 0<n) {a b : List Bool} (ha : a.length = n) (hb : b.length = n) :
    strm hn a ≺ strm hn b ↔ Order.LtG a b := by
  rw [ltG_pre hn (show Per (strm hn a) n from DD.periodic hn _)
    (show Per (strm hn b) n from DD.periodic hn _)]
  rw [pre_strm hn ha, pre_strm hn hb]

theorem strm_leG {n : Nat} (hn : 0<n) {a b : List Bool} (ha : a.length = n) (hb : b.length = n) :
    strm hn a ≼ strm hn b ↔ Order.LeG a b := by
  unfold DD.LeG; rw [strm_ltG hn hb ha]
  unfold Order.LtG Order.LeG
  rw [Order.grayCmp_swap (by omega : a.length = b.length)]
  cases Order.grayCmp false a b <;> decide

theorem strm_rot {n : Nat} (hn : 0<n) (a b : List Bool) (h : (a++b).length = n) :
    strm hn (b++a) = R (strm hn (a++b)) a.length := by
  unfold strm; rw [rot_swap hn a b h, stream_rot]

theorem strm_inj {n : Nat} (hn : 0<n) {a b : List Bool} (ha : a.length = n) (hb : b.length = n)
    (e : strm hn a = strm hn b) : a = b := by
  rw [← pre_strm hn ha, e, pre_strm hn hb]

theorem big_strm {n : Nat} (hn : 0<n) {w : List Bool} (h : w.length = n) :
    Big (strm hn w) ↔ ∀ r, Order.IsRot w r → Order.LeG r w := by
  constructor
  · rintro B r ⟨u, v, rfl, rfl⟩
    have := B u.length
    rw [← strm_rot hn u v h] at this
    exact (strm_leG hn (by simpa [Nat.add_comm] using h) h).1 this
  · intro H i
    have lt := Nat.mod_lt i hn
    have e : w.take (i%n) ++ w.drop (i%n) = w := List.take_append_drop _ _
    have q := strm_rot hn (w.take (i%n)) (w.drop (i%n)) (by rw [e, h])
    rw [e, List.length_take, h, Nat.min_eq_left (Nat.le_of_lt lt)] at q
    have p : Per (strm hn w) n := DD.periodic hn _
    rw [← p.red, ← q]
    exact (strm_leG hn (by simp; omega) h).2 (H _ ⟨_, _, e.symm, rfl⟩)

/-! ## 4. The comparator -/

/-- The Python string of `sound.py`: a leading 1, then the runs, the last ones-run one shorter.
This is the maximum-rank (tag in front) representative stream, not the P17 minimum. -/
def tagL (X : List Nat) : List Bool := true :: (Order.runWord false X).dropLast

theorem ends_one : ∀ (X : List Nat) (b : Bool), Order.Pos X → X ≠ [] →
    (X.length + b.toNat) % 2 = (if b then 0 else 0) → ∃ U, Order.runWord b X = U ++ [true]
  | [], _, _, h, _ => absurd rfl h
  | [k], b, hp, _, e => by
    have k0 := hp k (by simp)
    cases b with
    | false => simp at e
    | true =>
      refine ⟨List.replicate (k-1) true, ?_⟩
      rw [show [true] = List.replicate 1 true from rfl, List.replicate_append_replicate,
        Nat.sub_add_cancel k0]
      simp [Order.runWord]
  | k::l::X, b, hp, _, e => by
    obtain ⟨U, h⟩ := ends_one (l::X) (!b) (fun a m => hp a (List.mem_cons_of_mem _ m)) (by simp)
      (by cases b <;> simp at e ⊢ <;> omega)
    exact ⟨List.replicate k b ++ U, by rw [Order.runWord, h, List.append_assoc]⟩

theorem Valid.tag {n : Nat} {X : List Nat} (h : Valid n X) :
    ∃ U, Order.runWord false X = U ++ [true] ∧ tagL X = true :: U ∧ U.length + 1 = n := by
  obtain ⟨U, e⟩ := ends_one X false h.pos h.ne (by simpa using h.even)
  refine ⟨U, e, by simp [tagL, e], ?_⟩
  have := congrArg List.length e
  rw [Order.runWord_length, h.sum] at this; simpa using this.symm

theorem Valid.tag_length {n : Nat} {X : List Nat} (h : Valid n X) : (tagL X).length = n := by
  obtain ⟨U, _, e, l⟩ := h.tag; rw [e]; simpa using l

theorem tag_cmp {n : Nat} {X Y : List Nat} (hX : Valid n X) (hY : Valid n Y) :
    Order.grayCmp false (tagL Y) (tagL X) = Order.runCmpNaive false false X Y := by
  obtain ⟨U, eU, tU, lU⟩ := hX.tag
  obtain ⟨V, eV, tV, lV⟩ := hY.tag
  rw [tU, tV, Order.front_tag_reverses, ← Order.grayCmp_swap (by omega),
    ← Order.end_tag_preserves (by omega), ← eU, ← eV, ← Order.runCmp_correct _ _ _ _ hX.pos hY.pos,
    Order.naive_correct _ _ _ _ hX.pos hY.pos (by rw [hX.sum, hY.sum])]

/-- **Strict comparator.** `better(X,Y,True)` says X is strictly EARLIER in the reverse
Gray listing, i.e. the stream of Y is `≺` the stream of X. -/
theorem better_strict {n : Nat} (hn : 0<n) {X Y : List Nat} (hX : Valid n X) (hY : Valid n Y) :
    better true 0 X Y ↔ strm hn (tagL Y) ≺ strm hn (tagL X) := by
  rw [strm_ltG hn hY.tag_length hX.tag_length, Order.LtG, tag_cmp hX hY]
  have := loop_naive (true = false ∧ X.length = Y.length) X Y 0 1
  simpa [better] using this

/-- **Default comparator.** `better(X,Y)` is `stream Y ≼ stream X`; ties are accepted. -/
theorem better_iff {n : Nat} (hn : 0<n) {X Y : List Nat} (hX : Valid n X) (hY : Valid n Y) :
    better false 0 X Y ↔ strm hn (tagL Y) ≼ strm hn (tagL X) := by
  rw [strm_leG hn hY.tag_length hX.tag_length, Order.LeG, tag_cmp hX hY]
  have := loop_naive (false = false ∧ X.length = Y.length) X Y 0 1
  have q : better false 0 X Y ↔ (Order.runCmpNaive false false X Y = .lt ∨
      (Order.runCmpNaive false false X Y = .eq ∧ X.length = Y.length)) := by
    simpa [better] using this
  rw [q]
  constructor
  · rintro (h | h)
    · rw [h]; decide
    · rw [h.1]; decide
  · intro h
    cases c : Order.runCmpNaive false false X Y with
    | lt => exact .inl rfl
    | gt => exact absurd c h
    | eq => exact .inr ⟨rfl, by rw [naive_eq X Y _ _ hX.pos hY.pos (by rw [hX.sum, hY.sum]) c]⟩

/-- **Equality case.** Two valid lists give the same stream only when they are the same list. -/
theorem tag_inj {n : Nat} (hn : 0<n) {X Y : List Nat} (hX : Valid n X) (hY : Valid n Y) :
    strm hn (tagL X) = strm hn (tagL Y) ↔ X = Y := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have t := strm_inj hn hX.tag_length hY.tag_length e
  apply naive_eq X Y false false hX.pos hY.pos (by rw [hX.sum, hY.sum])
  rw [← tag_cmp hX hY]
  exact (Order.grayCmp_eq_iff _ _ _ (by rw [t])).2 t.symm

/-! ## 5. Truncation and the missing guards -/

theorem loop_mono {a b : Prop} (ab : ¬ a) : ∀ (k m : Nat) (X Y : List Nat) (i o : Nat), k ≤ m →
    loop a k i o X Y → loop b m i o X Y
  | 0, _, _, _, _, _, _, h => by unfold loop at h; exact absurd h ab
  | _+1, _, [], _, _, _, _, h => by unfold loop at h; exact absurd h ab
  | _+1, _, _::_, [], _, _, _, h => by unfold loop at h; exact absurd h ab
  | k+1, 0, _::_, _::_, _, _, l, _ => by omega
  | k+1, m+1, x::X, y::Y, i, o, l, h => by
    unfold loop at h ⊢
    exact h.imp id (fun g => ⟨g.1, loop_mono ab k m X Y _ _ (by omega) g.2⟩)

/-- Truncation is sound for strict comparisons (one-way). -/
theorem trunc_sound (t : Nat) {X Y : List Nat} (h : better true t X Y) : better true 0 X Y :=
  loop_mono (by simp) _ _ X Y 0 1 (by omega) h

/-- It is not complete: `1011` against `1010`, decided only at the dropped last entry. -/
theorem trunc_incomplete : ¬ better true 1 [1,3] [1,1,1,1] ∧ better true 0 [1,3] [1,1,1,1] := by
  decide

/-- Without equal totals the test misses equal streams: `10` and `1010`. -/
theorem totals_needed : ¬ better false 0 [1,1] [1,1,1,1] ∧
    strm (n:=4) (by decide) (tagL [1,1] ++ tagL [1,1]) = strm (n:=4) (by decide) (tagL [1,1,1,1]) := by
  constructor
  · decide
  · rfl

/-- Without positivity a strict verdict can be false: both lists spell the word `1`. -/
theorem positivity_needed : better true 0 [0,0,0,1] [0,1] ∧ tagL [0,0,0,1] = tagL [0,1] := by
  decide

/-! ## 6. Run lists, starts and rotations -/

def flat : List (Nat × Nat) → List Nat
  | [] => []
  | p::L => p.1 :: p.2 :: flat L

theorem flat_length (L) : (flat L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flat, ih]; omega
theorem flat_append (A B) : flat (A++B) = flat A ++ flat B := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [flat, ih]
theorem flat_sum (L) : (flat L).sum = size L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flat, ih, size]; omega
theorem flat_inj : ∀ {A B}, flat A = flat B → A = B
  | [], [], _ => rfl
  | [], _::_, h => by simp [flat] at h
  | _::_, [], h => by simp [flat] at h
  | (a,b)::A, (c,d)::B, h => by
    simp [flat] at h; obtain ⟨rfl, rfl, h⟩ := h; rw [flat_inj h]

/-- Adapter to the flat lists of `Dispatch`. -/
theorem runs_flat (L) : Dispatch.runs (flat L) = word L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flat, Dispatch.runs, ih, word_cons, block]

/-- Validity of a cyclic list of (ones, zeros) pairs. -/
structure Good (n : Nat) (L : List (Nat × Nat)) : Prop where
  pos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2
  ne : L ≠ []
  size : size L = n

theorem Good.flatPos {n L} (h : Good n L) : Order.Pos (flat L) := by
  have : ∀ L : List (Nat × Nat), (∀ p ∈ L, 0<p.1 ∧ 0<p.2) → Order.Pos (flat L) := by
    intro L
    induction L with
    | nil => intro _ k hk; simp [flat] at hk
    | cons p L ih =>
      intro h k hk
      simp only [flat, List.mem_cons] at hk
      rcases hk with rfl | rfl | hk
      · exact (h p (by simp)).1
      · exact (h p (by simp)).2
      · exact ih (fun q m => h q (List.mem_cons_of_mem _ m)) k hk
  exact this L h.pos

theorem encodes_word {n : Nat} {L} (h : Good n L) : Dispatch.encodes (flat L) (toWord n (word L)) := by
  refine ⟨?_, by rw [flat_length]; omega, h.flatPos, ?_⟩
  · intro e; apply h.ne; exact flat_inj (B:=[]) e
  · rw [runs_flat]
    apply List.ext_getElem (by rw [runs_length, h.size]; simp)
    intro i a b
    simp [toWord, List.getD_eq_getElem?_getD, a]

/-- Position in `word L` of the last 1 of ones-run `s`. -/
def start (L : List (Nat × Nat)) (s : Nat) : Nat := size (L.take s) + ((L.getD s (0,0)).1 - 1)

theorem rotL_length (c l) : (rotL c l).length = l.length := by simp [rotL]
theorem rotL_get (c : Nat) (l : List Nat) (j : Nat) (h : j < l.length) :
    (rotL c l).getD j 0 = l.getD ((c+j) % l.length) 0 := by
  simp [rotL, List.getD_eq_getElem?_getD, h]
theorem list_getD_ext {a b : List Nat} (h : a.length = b.length)
    (e : ∀ j, j < a.length → a.getD j 0 = b.getD j 0) : a = b := by
  apply List.ext_getElem h
  intro i x y
  have := e i x
  simpa [List.getD_eq_getElem?_getD, x, y] using this
theorem rotL_rotL (a b l) : rotL a (rotL b l) = rotL (b+a) l := by
  apply list_getD_ext (by simp [rotL_length])
  intro j h
  simp only [rotL_length] at h
  have p : 0 < l.length := by omega
  rw [rotL_get _ _ _ (by rwa [rotL_length]), rotL_length, rotL_get _ _ _ (Nat.mod_lt _ p),
    rotL_get _ _ _ h, Nat.add_mod_mod, Nat.add_assoc]
theorem rotL_mod (a l) : rotL (a % l.length) l = rotL a l := by
  apply list_getD_ext (by simp [rotL_length])
  intro j h
  simp only [rotL_length] at h
  rw [rotL_get _ _ _ h, rotL_get _ _ _ h, Nat.mod_add_mod]
theorem rotL_append (u v : List Nat) : rotL u.length (u++v) = v++u := by
  apply list_getD_ext (by simp [rotL_length, Nat.add_comm])
  intro j h
  simp only [rotL_length, List.length_append] at h
  rw [rotL_get _ _ _ (by simpa using h), List.length_append]
  simp only [List.getD_eq_getElem?_getD]
  by_cases t : j < v.length
  · rw [Nat.mod_eq_of_lt (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left t]
    simp
  · rw [show u.length + j = (j - v.length) + (u.length + v.length) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega)]
theorem rotL_nil (l) : rotL 0 l = l := by simpa using rotL_append [] l

theorem cut_at {L : List (Nat × Nat)} {s : Nat} (h : s < L.length) :
    ∃ A o z B, L = A ++ (o,z)::B ∧ A.length = s := by
  refine ⟨L.take s, L[s].1, L[s].2, L.drop (s+1), ?_, by simp; omega⟩
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem zfirst_cut (A B : List (Nat × Nat)) (o z : Nat) :
    zfirst (flat (A ++ (o,z)::B)) A.length = z :: (flat B ++ (flat A ++ [o])) := by
  have : flat (A ++ (o,z)::B) = (flat A ++ [o]) ++ (z :: flat B) := by simp [flat_append, flat]
  rw [zfirst, this, show 2*A.length+1 = (flat A ++ [o]).length by simp [flat_length],
    rotL_append]
  simp

theorem runWord_flat (L : List (Nat × Nat)) (X : List Nat) :
    Order.runWord true (flat L ++ X) = word L ++ Order.runWord true X := by
  induction L with
  | nil => simp [flat, word]
  | cons p L ih => simp [flat, Order.runWord, ih, word_cons, block]

theorem sum_rotL_mem {c : Nat} {l : List Nat} {a : Nat} (h : a ∈ rotL c l) (hp : 0 < l.length) : a ∈ l := by
  simp only [rotL, List.mem_map, List.mem_range] at h
  obtain ⟨j, _, rfl⟩ := h
  have := Nat.mod_lt (c+j) hp
  simp [List.getD_eq_getElem?_getD, this]

theorem Good.length_pos {n L} (h : Good n L) : 0 < L.length := by
  cases L with
  | nil => exact absurd rfl h.ne
  | cons _ _ => simp

theorem Good.valid {n L s} (h : Good n L) (hs : s < L.length) : Valid n (zfirst (flat L) s) := by
  obtain ⟨A, o, z, B, rfl, rfl⟩ := cut_at hs
  refine ⟨fun a m => h.flatPos a (sum_rotL_mem m (by rw [flat_length]; omega)), ?_, ?_, ?_⟩
  · rw [zfirst_cut]; simp
  · rw [zfirst, rotL_length, flat_length]; omega
  · rw [zfirst_cut, ← h.size, ← flat_sum, flat_append]; simp [flat]; omega

/-- The list read by the comparator spells the rotation of `word L` starting at the last 1
before zero run `s`. -/
theorem tag_start {n L s} (hn : 0<n) (h : Good n L) (hs : s < L.length) :
    strm hn (tagL (zfirst (flat L) s)) = R (strm hn (word L)) (start L s) := by
  obtain ⟨A, o, z, B, rfl, rfl⟩ := cut_at hs
  have o0 := (h.pos (o,z) (by simp)).1
  obtain ⟨o, rfl⟩ : ∃ k, o = k+1 := ⟨o-1, by simp at o0; omega⟩
  have w : word (A ++ (o+1,z)::B) = (word A ++ List.replicate o true) ++
      (true :: (List.replicate z false ++ word B)) := by
    rw [word_append, word_cons, block, ← List.replicate_append_replicate (n:=o) (m:=1)]; simp
  have t : tagL (zfirst (flat (A ++ (o+1,z)::B)) A.length) =
      (true :: (List.replicate z false ++ word B)) ++ (word A ++ List.replicate o true) := by
    rw [zfirst_cut, tagL, Order.runWord, Bool.not_false, runWord_flat, runWord_flat]
    simp only [Order.runWord, List.append_nil]
    rw [List.replicate_succ', ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      List.dropLast_concat]
    simp
  have l : ((word A ++ List.replicate o true) ++
      (true :: (List.replicate z false ++ word B))).length = n := by rw [← w, runs_length, h.size]
  rw [t, w, strm_rot hn _ _ l]
  congr 1
  simp [start, runs_length]

/-- Same statement for the rotated `DD.Word`, the tagged representative used in edges. -/
def tagged (n : Nat) (hn : 0<n) (L : List (Nat × Nat)) (s : Nat) : Word n :=
  rot hn (toWord n (word L)) (start L s)

theorem tagged_stream {n L s} (hn : 0<n) (h : Good n L) (hs : s < L.length) :
    stream hn (tagged n hn L s) = strm hn (tagL (zfirst (flat L) s)) := by
  rw [tag_start hn h hs, tagged, stream_rot]; rfl

/-! ## 7. Canonicality -/

def group : List Nat → List (Nat × Nat)
  | a::b::l => (a,b) :: group l
  | _ => []
theorem group_runs : ∀ X : List Nat, X.length % 2 = 0 → Order.pairRuns (group X) = X
  | [], _ => rfl
  | [_], h => by simp at h
  | a::b::l, h => by simp [group, Order.pairRuns, group_runs l (by simp at h; omega)]
theorem pairRuns_length (P) : (Order.pairRuns P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p L ih => simp [Order.pairRuns, ih]; omega
theorem pairRuns_append (A B) : Order.pairRuns (A++B) = Order.pairRuns A ++ Order.pairRuns B := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [Order.pairRuns, ih]
theorem posP_of : ∀ P, Order.Pos (Order.pairRuns P) → Order.PosP P
  | [], _ => by intro q h; simp at h
  | p::P, h => by
    intro q m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨h _ (by simp [Order.pairRuns]), h _ (by simp [Order.pairRuns])⟩
    · exact posP_of P (fun k hk => h k (by simp [Order.pairRuns, hk])) q m

theorem zfirst_shift (l : List Nat) (s c k : Nat) (hl : l.length = 2*k) :
    rotL (2*c) (zfirst l s) = zfirst l ((s+c)%k) := by
  rw [zfirst, zfirst, rotL_rotL, ← rotL_mod (2*s+1+2*c), ← rotL_mod (2*((s+c)%k)+1), hl]
  congr 1
  rw [← Nat.mul_mod_mul_left, Nat.mod_add_mod]
  congr 1; omega

/-- **Canonicality.** `canonical(tag,cons,lst,s)` tests the default comparison against every
other zero-run start. For positive runs of total n this is exactly `DD.Big`, which quantifies
over ALL rotations. -/
theorem canonical_iff {n L s} (hn : 0<n) (h : Good n L) (hs : s < L.length) :
    (∀ t, t < L.length → t ≠ s → better false 0 (zfirst (flat L) s) (zfirst (flat L) t)) ↔
      Big (stream hn (tagged n hn L s)) := by
  have vs := h.valid hs
  rw [tagged_stream hn h hs]
  constructor
  · intro H
    obtain ⟨U, eU, tU, lU⟩ := vs.tag
    rw [big_strm hn vs.tag_length, tU, ← Order.canon_iff_front_max, ← eU]
    have g := group_runs _ vs.even
    have pw : Order.runWord false (zfirst (flat L) s) = Order.pairWord (group (zfirst (flat L) s)) := by
      rw [Order.pairWord, g]
    have pp : Order.PosP (group (zfirst (flat L) s)) := posP_of _ (by rw [g]; exact vs.pos)
    rw [pw, Order.canon_iff_pairs pp]
    intro A B e
    have eX : zfirst (flat L) s = Order.pairRuns A ++ Order.pairRuns B := by
      rw [← pairRuns_append, ← e, g]
    have eY : Order.pairRuns (B++A) = zfirst (flat L) ((s+A.length) % L.length) := by
      rw [← zfirst_shift _ _ _ _ (flat_length L), eX, ← pairRuns_length, rotL_append, pairRuns_append]
    have ht := Nat.mod_lt (s+A.length) h.length_pos
    have vt := h.valid ht
    rw [Order.pairCmp, g, eY,
      ← Order.naive_correct _ _ _ _ vs.pos vt.pos (by rw [vs.sum, vt.sum]), ← tag_cmp vs vt]
    by_cases q : (s+A.length) % L.length = s
    · rw [q]; rw [(Order.grayCmp_eq_iff _ _ _ rfl).2 rfl]; decide
    · exact (strm_leG hn vt.tag_length vs.tag_length).1 ((better_iff hn vs vt).1 (H _ ht q))
  · intro B t ht _
    rw [better_iff hn vs (h.valid ht), tag_start hn h ht, tag_start hn h hs] at *
    have p : Per (strm hn (word L)) n := DD.periodic hn _
    have := B ((n - start L s % n) + start L t)
    rw [rr, ← p.red, ← Nat.add_assoc] at this
    have e : (start L s + (n - start L s % n) + start L t) % n = start L t % n := by
      have h1 := Nat.mod_add_div (start L s) n
      have h2 := Nat.mod_lt (start L s) hn
      have : start L s + (n - start L s % n) = n * (start L s / n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_add_mod]
    rwa [e, p.red] at this

/-- Some start is always canonical. -/
theorem canonical_exists {n L} (hn : 0<n) (h : Good n L) :
    ∃ s, s < L.length ∧ Big (stream hn (tagged n hn L s)) := by
  have lp := h.length_pos
  obtain ⟨s, _, l, m⟩ := chooseBest (fun s => stream hn (tagged n hn L s)) (fun _ => True)
    (fun a b => b ≼ a) irr (fun a b => total b a) (fun a b => b.tr a) 0 (L.length-1) trivial (by omega)
  refine ⟨s, by omega, (canonical_iff hn h (by omega)).1 fun t ht _ => ?_⟩
  rw [better_iff hn (h.valid (by omega)) (h.valid ht), ← tagged_stream hn h ht,
    ← tagged_stream hn h (by omega)]
  exact m t trivial (by omega)

/-! ## 8. Orbits -/

theorem tagged_orbit {n : Nat} (hn : 0<n) (L s) : DD.rep hn (tagged n hn L s) = DD.rep hn (toWord n (word L)) :=
  rep_rot _

theorem big_unique {n : Nat} {hn : 0<n} {a b : Word n} (ha : Big (stream hn a)) (hb : Big (stream hn b))
    (e : DD.rep hn a = DD.rep hn b) : a = b := by
  obtain ⟨k, _, rfl⟩ := rep_rel e
  apply undoStream (hn:=hn)
  have h1 := ha k
  have h2 := hb (n - k%n)
  rw [← stream_rot] at h1 h2
  rw [unrot] at h2
  exact h2.antisym h1

/-- `alln.eqcyc`, as the disjunction of the returned conditions. -/
def eqcyc (l m : List Nat) : Prop :=
  l.length = m.length ∧ ∃ r, r < l.length/2 ∧ ∀ j, j < l.length → l.getD ((j+2*r) % l.length) 0 = m.getD j 0

theorem eqcyc_rotL (l m : List Nat) : eqcyc l m ↔ ∃ r, r < l.length/2 ∧ rotL (2*r) l = m := by
  constructor
  · rintro ⟨h, r, hr, e⟩
    refine ⟨r, hr, list_getD_ext (by rw [rotL_length, h]) fun j hj => ?_⟩
    rw [rotL_length] at hj
    rw [rotL_get _ _ _ hj, Nat.add_comm, e j hj]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(rotL_length _ _).symm, r, hr, fun j hj => by rw [rotL_get _ _ _ hj, Nat.add_comm]⟩

/-- **Necklace equality.** For positive run lists, `eqcyc` is equality in the rotation
quotient; so its negation (the distinctness obligations) gives distinct necklaces. -/
theorem eqcyc_iff {n L M} (hn : 0<n) (hL : Good n L) (hM : Good n M) :
    eqcyc (flat L) (flat M) ↔ DD.rep hn (toWord n (word L)) = DD.rep hn (toWord n (word M)) := by
  rw [eqcyc_rotL]
  constructor
  · rintro ⟨r, hr, e⟩
    rw [flat_length] at hr
    have c : flat L = flat (L.take r) ++ flat (L.drop r) := by
      rw [← flat_append, List.take_append_drop]
    have : M = L.drop r ++ L.take r := by
      apply flat_inj
      rw [← e, c, show 2*r = (flat (L.take r)).length by rw [flat_length, List.length_take]; omega,
        rotL_append, flat_append]
    subst this
    have w : word L = word (L.take r) ++ word (L.drop r) := by
      rw [← word_append, List.take_append_drop]
    rw [word_append, rot_swap hn (word (L.take r)) (word (L.drop r))
      (by rw [← w, runs_length, hL.size]), ← w, rep_rot]
  · intro e
    obtain ⟨s, hs, bs⟩ := canonical_exists hn hL
    obtain ⟨t, ht, bt⟩ := canonical_exists hn hM
    have q := big_unique bs bt (by rw [tagged_orbit, tagged_orbit, e])
    have q := congrArg (stream hn) q
    rw [tagged_stream hn hL hs, tagged_stream hn hM ht, tag_inj hn (hL.valid hs) (hM.valid ht)] at q
    have len := congrArg List.length q
    simp only [zfirst, rotL_length, flat_length] at len
    have k0 := hL.length_pos
    refine ⟨(s + (L.length - t)) % L.length, by rw [flat_length]; have := Nat.mod_lt (s + (L.length - t)) k0; omega, ?_⟩
    have g := congrArg (rotL (2*L.length - (2*t+1))) q
    simp only [zfirst] at g
    rw [rotL_rotL, rotL_rotL, show 2*t+1 + (2*L.length - (2*t+1)) = (flat M).length by
      rw [flat_length]; omega, ← rotL_mod (flat M).length, Nat.mod_self, rotL_nil] at g
    rw [← g, ← rotL_mod (2*s+1 + _), flat_length, ← Nat.mul_mod_mul_left]
    congr 2; omega

/-! ## 9. Edges and weight -/

/-- `norm_cases`: deleting an empty zeros run and merging the ones on both sides keeps the word. -/
theorem merge (A B : List (Nat × Nat)) (o o' z : Nat) :
    word (A ++ (o,0)::(o',z)::B) = word (A ++ (o+o',z)::B) := by
  simp [word_append, word_cons, block, ← List.replicate_append_replicate]

/-- `add_one`, soundness: if the split list spells a rotation of Q, all representatives of the
two orbits are adjacent. Built on `RunWords.split_adj`. -/
theorem add_one_sound {n : Nat} (hn : 0<n) (A B Q : List (Nat × Nat)) (o j k a b : Nat)
    (h : size (A ++ (o,j+1+k)::B) = n)
    (e : ∃ d, rot hn (toWord n (word (A ++ (o,j)::(1,k)::B))) d = toWord n (word Q)) :
    OrbAdj hn (rot hn (toWord n (word (A ++ (o,j+1+k)::B))) a) (rot hn (toWord n (word Q)) b) := by
  obtain ⟨d, e⟩ := e
  rw [← e, rot_add]
  exact split_adj hn A B o j k a (d+b) h

theorem weight_word {n L} (h : size L = n) : weight (toWord n (word L)) = ones L := by
  have e : (List.finRange n).map (toWord n (word L)) = word L := by
    apply List.ext_getElem (by simp [runs_length, h])
    intro i a b
    simp [toWord, List.getD_eq_getElem?_getD, b]
  rw [← runs_count, weight, ← List.countP_eq_length_filter, List.count, ← e, List.countP_map, e]
  congr 1
  funext i; simp

theorem weight_tagged {n : Nat} (hn : 0<n) {L} (s : Nat) (h : size L = n) :
    weight (tagged n hn L s) = ones L := by rw [tagged, BandFlow.wt_rot, weight_word h]

/-! ## 9b. The P17 list Q (increasing minimum rank)

`DD.tag n x = takeBits n (R x 1)` moves the leading 1 of a maximum to the end. -/

theorem tagged_head {n L s} (hn : 0<n) (h : Good n L) (hs : s < L.length) :
    stream hn (tagged n hn L s) 0 = true := by
  rw [tagged_stream hn h hs]
  simp [strm, stream, toWord, tagL]

/-- For 1-initial streams, reverse maximum order is increasing order of the tags. -/
theorem tag_order {n : Nat} (hn : 0<n) {x y : W} (px : Per x n) (py : Per y n)
    (hx : x 0 = true) (hy : y 0 = true) :
    y ≺ x ↔ stream hn (tag n x) ≺ stream hn (tag n y) := by
  rw [tagStream hn px, tagStream hn py]
  exact ⟨(eq1 hy hx).shrink (oneP hy), (eq1 hx hy).down (oneP hx)⟩

/-- The tag of a canonical chain word is a member of Q. -/
theorem tag_mem {n L s} (hn : 0<n) (h : Good n L) (hs : s < L.length) {Q : List (Word n)}
    (O : Ordered hn Q) (b : Big (stream hn (tagged n hn L s))) :
    tag n (stream hn (tagged n hn L s)) ∈ Q := by
  rw [O.1, tagStream hn (DD.periodic hn _)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  exact b.bottom (DD.periodic hn _) ⟨0, tagged_head hn h hs⟩

/-- **Position bridge.** On the ordered P17 list, `better(X,Y,True)` is exactly "earlier in Q". -/
theorem better_position {n L M s t i j} (hn : 0<n) (hL : Good n L) (hM : Good n M)
    (hs : s < L.length) (ht : t < M.length) {Q : List (Word n)} (O : Ordered hn Q)
    (hi : At Q i (tag n (stream hn (tagged n hn L s))))
    (hj : At Q j (tag n (stream hn (tagged n hn M t)))) :
    better true 0 (zfirst (flat L) s) (zfirst (flat M) t) ↔ i < j := by
  rw [better_strict hn (hL.valid hs) (hM.valid ht), ← tagged_stream hn hL hs,
    ← tagged_stream hn hM ht, tag_order hn (DD.periodic hn _) (DD.periodic hn _)
      (tagged_head hn hL hs) (tagged_head hn hM ht),
    ← rank_lt (DD.periodic hn _) (DD.periodic hn _) hn]
  obtain ⟨li, ei⟩ := hi
  obtain ⟨lj, ej⟩ := hj
  have pw := List.pairwise_iff_getElem.1 O.2
  constructor
  · intro v
    apply Nat.lt_of_not_ge; intro ge
    rcases Nat.lt_or_eq_of_le ge with g | g
    · have := pw j i lj li g; rw [ei, ej] at this; omega
    · subst g; rw [← ei, ← ej] at v; omega
  · intro g
    have := pw i j li lj g; rwa [ei, ej] at this

/-- Everything a chain step asserts, as one statement about `DD`. -/
structure Step (n : Nat) (hn : 0<n) (p u₀ u₁ : Word n) : Prop where
  big₀ : Big (stream hn u₀)
  big₁ : Big (stream hn u₁)
  forward : stream hn u₀ ≺ stream hn p
  add : OrbAdj hn p u₀
  cut : OrbAdj hn u₀ u₁
  up : weight u₀ = weight p + 1
  even : weight u₀ % 2 = 0

/-! ## 10. 10000 and 10010 -/

/-- 10000 precedes 10010 in reverse rank; 10010 is the `≺`-smaller stream. -/
theorem example_direction :
    better true 0 (zfirst (flat [(1,4)]) 0) (zfirst (flat [(1,2),(1,1)]) 0) ∧
    stream (n:=5) (by decide) (tagged 5 (by decide) [(1,2),(1,1)] 0) ≺
      stream (n:=5) (by decide) (tagged 5 (by decide) [(1,4)] 0) := by
  have h1 : Good 5 [(1,4)] := ⟨by simp, by simp, rfl⟩
  have h2 : Good 5 [(1,2),(1,1)] := ⟨by simp, by simp, rfl⟩
  have b : better true 0 (zfirst (flat [(1,4)]) 0) (zfirst (flat [(1,2),(1,1)]) 0) := by decide
  refine ⟨b, ?_⟩
  rw [tagged_stream _ h2 (by decide), tagged_stream _ h1 (by decide)]
  exact (better_strict _ (h1.valid (by decide)) (h2.valid (by decide))).1 b

/-- Moving the tag 1 from the front to the end (the P17 minimum convention) reverses the order
of 1-initial words of one length. -/
theorem tag_rotation {n : Nat} (hn : 0<n) {u v : List Bool} (hu : u.length+1 = n) (hv : v.length+1 = n) :
    strm hn (true::u) ≺ strm hn (true::v) ↔ strm hn (v++[true]) ≺ strm hn (u++[true]) := by
  rw [strm_ltG hn (by simpa using hu) (by simpa using hv),
    strm_ltG hn (by simpa using hv) (by simpa using hu)]
  exact Order.direction (by omega)

/-! ## 11. Two real legs, for every odd n ≥ 17

The run-list identities are definitional. The integer facts are the exported Stage 9
theorems, named where they are used; `omega` only transports them from `Int` to `Nat`. -/

/-- Explicit listings for 2 to 5 zero runs. -/
theorem zf20 (a b c d : Nat) : zfirst (flat [(a,b),(c,d)]) 0 = [b,c,d,a] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf21 (a b c d : Nat) : zfirst (flat [(a,b),(c,d)]) 1 = [d,a,b,c] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf30 (a b c d e f : Nat) : zfirst (flat [(a,b),(c,d),(e,f)]) 0 = [b,c,d,e,f,a] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf31 (a b c d e f : Nat) : zfirst (flat [(a,b),(c,d),(e,f)]) 1 = [d,e,f,a,b,c] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf32 (a b c d e f : Nat) : zfirst (flat [(a,b),(c,d),(e,f)]) 2 = [f,a,b,c,d,e] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf40 (a b c d e f g h : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h)]) 0 = [b,c,d,e,f,g,h,a] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf41 (a b c d e f g h : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h)]) 1 = [d,e,f,g,h,a,b,c] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf42 (a b c d e f g h : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h)]) 2 = [f,g,h,a,b,c,d,e] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf43 (a b c d e f g h : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h)]) 3 = [h,a,b,c,d,e,f,g] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf50 (a b c d e f g h i j : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h),(i,j)]) 0 = [b,c,d,e,f,g,h,i,j,a] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf51 (a b c d e f g h i j : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h),(i,j)]) 1 = [d,e,f,g,h,i,j,a,b,c] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf52 (a b c d e f g h i j : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h),(i,j)]) 2 = [f,g,h,i,j,a,b,c,d,e] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf53 (a b c d e f g h i j : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h),(i,j)]) 3 = [h,i,j,a,b,c,d,e,f,g] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]
theorem zf54 (a b c d e f g h i j : Nat) : zfirst (flat [(a,b),(c,d),(e,f),(g,h),(i,j)]) 4 = [j,a,b,c,d,e,f,g,h,i] := by
  simp [zfirst, rotL, flat, List.range, List.range.loop]

theorem better_cons {s : Bool} {x y : Nat} {X Y : List Nat} (h : x > y) :
    better s 0 (x::X) (y::Y) := by
  unfold better
  rw [List.length_cons, List.length_cons, Nat.succ_min_succ, Nat.sub_zero]
  unfold loop
  exact .inl ⟨by omega, by simpa using h⟩

/-- **Ordinary leg `T1(1)b`** (`h3` is the leg condition `n-8-2t-2 ≥ 5`).
prev `[4+2t, n-8-2t, 1, 3]`, u₀ `[4+2t,1,1,n-10-2t,1,3]` at start 1, u₁ `[6+2t,n-10-2t,1,3]`. -/
theorem leg_T11b (t mm n : Nat) (h0 : n = 2*mm+1) (h1 : 17 ≤ n) (h3 : 15 + 2*t ≤ n) (hn : 0<n) :
    Step n hn (tagged n hn [(4+2*t,n-8-2*t),(1,3)] 0)
      (tagged n hn [(4+2*t,1),(1,n-10-2*t),(1,3)] 1)
      (tagged n hn [(6+2*t,n-10-2*t),(1,3)] 0) := by
  have r1 := X09R3.ob691 (t:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have c1 := X09R3.ob692 (t:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have r0 := X09R3.ob693 (t:Int) mm n (by omega) (by omega) (by omega) (by omega) (by omega)
  have c0 := X09R3.ob694 (t:Int) mm n (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2 := X09R3.ob695 (t:Int) mm n (by omega) (by omega) (by omega) (by omega) (by omega)
  have gp : Good n [(4+2*t,n-8-2*t),(1,3)] := ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have g0 : Good n [(4+2*t,1),(1,n-10-2*t),(1,3)] := ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have g1 : Good n [(6+2*t,n-10-2*t),(1,3)] := ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have sp : n-8-2*t = 1+1+(n-10-2*t) := by omega
  constructor
  · refine (canonical_iff hn g0 (by simp)).1 fun i hi ne => ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi, ne with
    | 0, _, _ => rw [zf31, zf30]; exact better_cons (by omega)
    | 1, _, h => exact absurd rfl h
    | 2, _, _ => rw [zf31, zf32]; exact better_cons (by omega)
  · refine (canonical_iff hn g1 (by simp)).1 fun i hi ne => ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi, ne with
    | 0, _, h => exact absurd rfl h
    | 1, _, _ => rw [zf20, zf21]; exact better_cons (by omega)
  · rw [tagged_stream hn g0 (by simp), tagged_stream hn gp (by simp)]
    refine (better_strict hn (gp.valid (by simp)) (g0.valid (by simp))).1 ?_
    rw [zf20, zf31]; exact better_cons (by omega)
  · have := split_adj hn [] [(1,3)] (4+2*t) 1 (n-10-2*t)
      (start [(4+2*t,n-8-2*t),(1,3)] 0) (start [(4+2*t,1),(1,n-10-2*t),(1,3)] 1)
      (by rw [← sp]; exact gp.size)
    rw [← sp] at this; exact this
  · have m : word ([] ++ (4+2*t,0)::(1,0)::[(1,n-10-2*t),(1,3)]) = word [(6+2*t,n-10-2*t),(1,3)] := by
      rw [merge, List.nil_append]
      have := merge [] [(1,3)] (4+2*t+1) 1 (n-10-2*t)
      simp only [List.nil_append] at this
      rw [this, show 4+2*t+1+1 = 6+2*t by omega]
    refine add_one_sound hn [] [(1,n-10-2*t),(1,3)] [(6+2*t,n-10-2*t),(1,3)] (4+2*t) 0 0 _ _ (by simpa using g0.size) ⟨0, ?_⟩
    rw [rot_nil, m]
  · rw [weight_tagged hn _ g0.size, weight_tagged hn _ gp.size]; simp [ones] <;> omega
  · rw [weight_tagged hn _ g0.size]; simp [ones] <;> omega

/-- **Split and tied leg `T2odU`**, c = 2h+1, r = n-4h-7.
prev `[2,1,r,1,1,c-2,2,c]` at start 3; u₀ `[2,1,r,1,1,c-2,2,1,1,c-2]` at start 4;
u₁ `[2,1,r,1,1,c-2,4,c-2]` at start 3. In u₀ and u₁ the zero run `c-2` occurs twice, so the
first entries TIE for every h, and the ones-run after it decides. -/
theorem leg_T2odU (h mm n : Nat) (h0 : n = 2*mm+1) (h1 : 17 ≤ n) (h2 : 1 ≤ h) (h3 : 4*h+9 ≤ n)
    (hn : 0<n) :
    Step n hn (tagged n hn [(2,1),(n-4*h-7,1),(1,2*h-1),(2,2*h+1)] 3)
      (tagged n hn [(2,1),(n-4*h-7,1),(1,2*h-1),(2,1),(1,2*h-1)] 4)
      (tagged n hn [(2,1),(n-4*h-7,1),(1,2*h-1),(4,2*h-1)] 3) := by
  have pos := X09R3.ob876 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have a0 := X09R3.ob877 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have a1 := X09R3.ob878 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have b0 := X09R3.ob879 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have b1 := X09R3.ob880 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have b2 := X09R3.ob881 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have ev := X09R3.ob875 (h:Int) mm n (by omega) (by omega) (by omega) (by omega)
  have gp : Good n [(2,1),(n-4*h-7,1),(1,2*h-1),(2,2*h+1)] :=
    ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have g0 : Good n [(2,1),(n-4*h-7,1),(1,2*h-1),(2,1),(1,2*h-1)] :=
    ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have g1 : Good n [(2,1),(n-4*h-7,1),(1,2*h-1),(4,2*h-1)] :=
    ⟨by simp; omega, by simp, by simp [size]; omega⟩
  have sp : 2*h+1 = 1+1+(2*h-1) := by omega
  constructor
  · refine (canonical_iff hn g0 (by simp)).1 fun i hi ne => ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi, ne with
    | 0, _, _ =>
      rw [zf54, zf50]
      simp [better, loop]; omega
    | 1, _, _ =>
      rw [zf54, zf51]
      simp [better, loop]; omega
    | 2, _, _ =>
      rw [zf54, zf52]
      simp [better, loop]; omega
    | 3, _, _ =>
      rw [zf54, zf53]
      simp [better, loop]; omega
    | 4, _, q => exact absurd rfl q
  · refine (canonical_iff hn g1 (by simp)).1 fun i hi ne => ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi, ne with
    | 0, _, _ =>
      rw [zf43, zf40]
      simp [better, loop]; omega
    | 1, _, _ =>
      rw [zf43, zf41]
      simp [better, loop]; omega
    | 2, _, _ =>
      -- the tie: equal zero runs, then 2 < 4 with odd running count
      rw [zf43, zf42]
      simp [better, loop]
    | 3, _, q => exact absurd rfl q
  · rw [tagged_stream hn g0 (by simp), tagged_stream hn gp (by simp)]
    refine (better_strict hn (gp.valid (by simp)) (g0.valid (by simp))).1 ?_
    rw [zf43, zf54]; exact better_cons (by omega)
  · have := split_adj hn [(2,1),(n-4*h-7,1),(1,2*h-1)] [] 2 1 (2*h-1)
      (start [(2,1),(n-4*h-7,1),(1,2*h-1),(2,2*h+1)] 3)
      (start [(2,1),(n-4*h-7,1),(1,2*h-1),(2,1),(1,2*h-1)] 4)
      (by rw [← sp]; exact gp.size)
    rw [← sp] at this; exact this
  · refine add_one_sound hn [(2,1),(n-4*h-7,1),(1,2*h-1)] [(1,2*h-1)]
      [(2,1),(n-4*h-7,1),(1,2*h-1),(4,2*h-1)] 2 0 0 _ _ (by simpa using g0.size) ⟨0, ?_⟩
    rw [rot_nil, merge]
    have := merge [(2,1),(n-4*h-7,1),(1,2*h-1)] [] (2+1) 1 (2*h-1)
    rw [this]; rfl
  · rw [weight_tagged hn _ g0.size, weight_tagged hn _ gp.size]; simp [ones] <;> omega
  · rw [weight_tagged hn _ g0.size]; simp [ones] <;> omega

end Opus03

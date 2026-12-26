import Voltage63
namespace P63.Q
open Star
variable {k m : Nat}

theorem swap_swap (i : Fin m) (a : Slot m) : swap i (swap i a) = a := by
  cases a with
  | none => simp [swap]
  | some j => by_cases h : j = i <;> simp [swap, h]

/-- exchange the centre with leaf i -/
def exch (i : Fin m) (x : Board m) : Board m where
  atPos a := x.atPos (swap i a)
  inj a b h := by
    have := congrArg (swap i) (x.inj _ _ h)
    rwa [swap_swap, swap_swap] at this
  onto b := by
    obtain ⟨a, ha⟩ := x.onto b
    exact ⟨swap i a, by rw [swap_swap, ha]⟩
theorem exch_exch (i : Fin m) (x : Board m) : exch i (exch i x) = x :=
  Board.ext fun a => by simp [exch, swap_swap]
theorem edge_exch (i : Fin m) (x : Board m) : Edge x (exch i x) i := fun a => by
  simp [exch, swap_swap]
theorem edge_exch' (i : Fin m) (x : Board m) : Edge (exch i x) x i := fun _ => rfl
theorem edge_eq {i : Fin m} {x y : Board m} (h : Edge x y i) : y = exch i x :=
  Board.ext fun a => by
    have := h (swap i a)
    rwa [swap_swap] at this
theorem edge_symm {i : Fin m} {x y : Board m} (h : Edge x y i) : Edge y x i := by
  rw [edge_eq h]; exact edge_exch' i x

theorem big_inj {a b : Board k} (h : big a = big b) : a = b := by
  apply Board.ext
  intro s
  have := congrArg (fun x => x.atPos (some (toFin s))) h
  simp only [big, ofFin_toFin, Option.some.injEq] at this
  exact toFin_inj this

theorem big_none (a : Board k) : (big a).atPos none = none := rfl
theorem big_some (a : Board k) (s : Slot k) :
    (big a).atPos (some (toFin s)) = some (toFin (a.atPos s)) := by simp [big]
theorem big_mark {a : Board k} (h : a.atPos none = none) : (big a).atPos (some 0) = some 0 := by
  have := big_some a none
  rw [h] at this; exact this

/-- Every board with N in the centre is `big` of a small one. -/
theorem exists_big (w : Board (k+1)) (h : w.atPos none = none) : ∃ a : Board k, big a = w := by
  have key (i : Fin (k+1)) : ∃ j, w.atPos (some i) = some j := by
    cases e : w.atPos (some i) with
    | none => cases w.inj _ _ (e.trans h.symm)
    | some j => exact ⟨j, rfl⟩
  let f : Fin (k+1) → Fin (k+1) := fun i => (w.atPos (some i)).getD 0
  have hf (i) : w.atPos (some i) = some (f i) := by
    obtain ⟨j, hj⟩ := key i; simp [f, hj]
  refine ⟨⟨fun s => ofFin (f (toFin s)), ?_, ?_⟩, ?_⟩
  · intro a b e
    have e := congrArg toFin e
    rw [toFin_ofFin, toFin_ofFin] at e
    have := w.inj _ _ ((hf _).trans ((congrArg some e).trans (hf _).symm))
    exact toFin_inj (Option.some.inj this)
  · intro b
    obtain ⟨a, ha⟩ := w.onto (some (toFin b))
    cases a with
    | none => rw [h] at ha; cases ha
    | some i =>
      rw [hf] at ha
      exact ⟨ofFin i, by simp [Option.some.inj ha]⟩
  · apply Board.ext
    intro a
    cases a with
    | none => exact h.symm
    | some i => simp [big, hf]

theorem big_mul (a b : Board k) : big (mul a b) = mul (big a) (big b) := by
  apply Board.ext; intro s; cases s <;> simp [big, mul]
theorem big_one : big (one k) = one (k+1) := by
  apply Board.ext; intro s; cases s <;> simp [big, one]
theorem big_pow (t : Board k) (n : Nat) : pow (big t) n = big (pow t n) := by
  induction n with
  | zero => exact big_one.symm
  | succ n ih => simp only [pow, ih, big_mul]
theorem big_order {t : Board k} (h : Small t) : pow (big t) (k+1) = one (k+1) := by
  rw [big_pow, h.order, big_one]
theorem big_markers {t : Board k} (h : Small t) :
    ∃ M N, M ≠ N ∧ (big t).atPos M = M ∧ (big t).atPos N = N :=
  ⟨some 0, none, by simp, big_mark h.fix, rfl⟩

/-- Every admissible relabeling with normalised markers comes from a small one. -/
theorem exists_small (T : Board (k+1)) (h : T.atPos none = none) (h0 : T.atPos (some 0) = some 0)
    (o : pow T (k+1) = one (k+1)) : ∃ t : Board k, Small t ∧ big t = T := by
  obtain ⟨t, rfl⟩ := exists_big T h
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · have := big_some t none
    change (big t).atPos (some 0) = _ at this
    rw [h0] at this
    exact (toFin_inj (a := none) (Option.some.inj this)).symm
  · apply big_inj; rw [← big_pow, o, big_one]

/-- One step of the combined action on a board with N central is `g`. -/
theorem twist_big (t a : Board k) : twist (big t) (big a) = big (g t a) := by
  apply Board.ext
  intro s
  cases s with
  | none => rw [twist_none]; rfl
  | some i =>
    have e : i = succ (prv i) := (succ_prv i).symm
    rw [e, twist_some]
    simp only [big, g, mul, cycInv, toFin_ofFin, ofFin_toFin, prv_succ]

/-- the combined action to an integer power -/
noncomputable def spin (t : Board k) (z : Int) (x : Board (k+1)) : Board (k+1) :=
  izt (twist (big t)) (k+1) z x

theorem spin_big (t : Board k) (z : Int) (a : Board k) : spin t z (big a) = big (gz t z a) :=
  iter_map (g t) (twist (big t)) big (twist_big t) _ a
theorem spin_add {t : Board k} (h : Small t) (a b : Int) (x) :
    spin t a (spin t b x) = spin t (a+b) x := izt_add (by omega) (twist_order _ (big_order h)) a b x
theorem spin_zero (t : Board k) (z : Int) (h : z % ((k+1 : Nat):Int) = 0) (x) : spin t z x = x := by
  unfold spin izt; rw [h]; rfl
theorem spin_edge (t : Board k) (z : Int) (x y) (i) (h : Edge x y i) :
    Edge (spin t z x) (spin t z y) (iter succ (z % ((k+1 : Nat):Int)).toNat i) := iter_edge _ _ _ _ _ h
theorem gz_free {t : Board k} (h : Small t) (z : Int) (a : Board k) (e : gz t z a = a) :
    z % ((k+1 : Nat):Int) = 0 := by
  have e2 : spin t z (big a) = big a := by rw [spin_big, e]
  have f := twist_free _ (big_markers h) _ _ e2
  have p := Int.emod_nonneg z (show ((k+1 : Nat):Int) ≠ 0 by omega)
  have l := Int.emod_lt_of_pos z (show (0:Int) < ((k+1 : Nat):Int) by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at f
  omega

/-- The canonical representative: N on leaf 0, or N central and M on leaf 0. -/
def rep : QV k → Board (k+1)
| .ord a => exch 0 (big a)
| .add a _ => big a

/-- A fixed letter on leaf 0 before and after forces the zero shift. -/
theorem marker_zero (t : Board k) (x : Board (k+1)) (z : Int) (A : Slot (k+1))
    (hA : (big t).atPos A = A) (h : x.atPos (some 0) = A) (h' : (spin t z x).atPos (some 0) = A) :
    z % ((k+1 : Nat):Int) = 0 := by
  have a := iter_twist_some (big t) x (z % ((k+1 : Nat):Int)).toNat 0
  rw [h, pow_fix _ _ hA] at a
  have b := congrArg Fin.val (Option.some.inj ((spin t z x).inj _ _ (a.trans h'.symm)))
  rw [iter_succ_val] at b
  have p := Int.emod_nonneg z (show ((k+1 : Nat):Int) ≠ 0 by omega)
  have l := Int.emod_lt_of_pos z (show (0:Int) < ((k+1 : Nat):Int) by omega)
  rw [show (0 : Fin (k+1)).val = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at b
  omega

theorem rep_ord (a : Board k) : (rep (.ord a)).atPos (some 0) = none := by
  simp [rep, exch, swap, big]
theorem rep_ord_none (a : Board k) : (rep (.ord a)).atPos none = some (toFin (a.atPos none)) := by
  simp only [rep, exch, swap]; exact big_some a none
theorem spin_none (t : Board k) (z : Int) (x : Board (k+1)) (h : x.atPos none = none) :
    (spin t z x).atPos none = none := by
  unfold spin izt; rw [iter_twist_none, h, pow_fix]; rfl
theorem spin_none' (t : Board k) (z : Int) (x : Board (k+1)) (h : (spin t z x).atPos none = none) :
    x.atPos none = none := by
  unfold spin izt at h; rw [iter_twist_none] at h
  exact (pow (big t) _).inj _ _ (h.trans (pow_fix _ _ rfl _).symm)

/-- Canonical representatives are complete ... -/
theorem rep_cover {t : Board k} (h : Small t) (v : Board (k+1)) : ∃ q z, spin t z (rep q) = v := by
  have main (i : Fin (k+1)) (A) (hA : (big t).atPos A = A) (hi : v.atPos (some i) = A) :
      ∃ z, (spin t z v).atPos (some 0) = A := by
    refine ⟨((k+1 - i.val : Nat) : Int), ?_⟩
    unfold spin; rw [izt_nat (twist_order _ (big_order h))]
    have a := iter_twist_some (big t) v (k+1-i.val) i
    have e : iter succ (k+1-i.val) i = 0 := by
      apply Fin.ext; rw [iter_succ_val]
      have := i.isLt
      rw [show i.val + (k+1-i.val) = k+1 by omega, Nat.mod_self]; rfl
    rwa [e, hi, pow_fix _ _ hA] at a
  have back (q z) (e : rep q = spin t z v) : ∃ q z, spin t z (rep q) = v :=
    ⟨q, -z, by rw [e, spin_add h, Int.add_left_neg]; exact spin_zero t 0 (by simp) v⟩
  obtain ⟨a, ha⟩ := v.onto none
  cases a with
  | some i =>
    obtain ⟨z, hz⟩ := main i none rfl ha
    obtain ⟨a, e⟩ := exists_big (exch 0 (spin t z v)) hz
    exact back (.ord a) z (by simp only [rep]; rw [e, exch_exch])
  | none =>
    obtain ⟨b, hb⟩ := v.onto (some 0)
    cases b with
    | none => rw [ha] at hb; cases hb
    | some i =>
      obtain ⟨z, hz⟩ := main i (some 0) (big_mark h.fix) hb
      obtain ⟨a, e⟩ := exists_big (spin t z v) (spin_none t z v ha)
      have : a.atPos none = none := by
        have q := big_some a none
        rw [e] at q
        exact (toFin_inj (a := none) (Option.some.inj (hz.symm.trans q))).symm
      exact back (.add a this) z e

/-- ... and unique. -/
theorem rep_unique {t : Board k} (h : Small t) (q q' : QV k) (z : Int)
    (e : spin t z (rep q) = rep q') : q = q' ∧ z % ((k+1 : Nat):Int) = 0 := by
  cases q with
  | ord a =>
    cases q' with
    | ord b =>
      have z0 := marker_zero t _ z none rfl (rep_ord a) (by rw [e]; exact rep_ord b)
      rw [spin_zero t z z0] at e
      have := congrArg (exch 0) e
      simp only [rep, exch_exch] at this
      exact ⟨by rw [big_inj this], z0⟩
    | add b hb =>
      have := spin_none' t z _ (by rw [e]; rfl)
      rw [rep_ord_none] at this; cases this
  | add a ha =>
    cases q' with
    | ord b =>
      have := spin_none t z (rep (.add a ha)) rfl
      rw [e, rep_ord_none] at this; cases this
    | add b hb =>
      have z0 := marker_zero t _ z (some 0) (big_mark h.fix) (big_mark ha)
        ((congrArg (fun x => x.atPos (some 0)) e).trans (big_mark hb))
      rw [spin_zero t z z0] at e
      have := big_inj e
      subst this; exact ⟨rfl, z0⟩

theorem flat_edge {a b : Board k} {i : Fin k} (e : Edge a b i) :
    Edge (exch 0 (big a)) (exch 0 (big b)) i.succ := by
  rw [edge_eq e]
  have h1 : i.succ ≠ 0 := Fin.succ_ne_zero i
  intro s
  cases s with
  | none => simp [exch, swap, h1, big, ofFin]
  | some j =>
    by_cases h0 : j = 0
    · subst h0; simp [exch, swap, big, h1.symm]
    · by_cases hj : j = i.succ
      · subst hj
        simp [exch, swap, big, ofFin, h1]
      · have hv : j.val ≠ 0 := fun e => h0 (Fin.ext e)
        have : (⟨j.val-1, by omega⟩ : Fin k) ≠ i := by
          intro e; apply hj; apply Fin.ext
          have := congrArg Fin.val e
          simp at this ⊢; omega
        simp [exch, swap, big, ofFin, h0, hj, hv, this]

/-- Steps are real adjacencies with the stated voltage. -/
theorem step_edge {t : Board k} (h : Small t) {q q' : QV k} {s : Int} (e : Step t q q' s) :
    ∃ c, Edge (rep q) (spin t s (rep q')) c := by
  cases e with
  | flat a b i e => exact ⟨i.succ, by rw [spin_zero t 0 (by simp)]; exact flat_edge e⟩
  | up a h' z => exact ⟨0, by simp only [rep]; rw [spin_big]; exact edge_exch' _ _⟩
  | down a h' z =>
    have := spin_edge t (-z) _ _ _ (edge_exch 0 (big (gz t z a)))
    rw [← spin_big t z a, spin_add h, spin_zero t _ (by rw [Int.add_left_neg]; simp)] at this
    exact ⟨_, by simp only [rep]; rw [← spin_big]; exact this⟩
theorem swap_zero {c : Fin (k+1)} (h : c ≠ 0) : swap c (some 0) = some 0 := by
  simp [swap, h.symm]

theorem ord_add {t : Board k} {a b : Board k} (hb : b.atPos none = none) {s : Int} {c}
    (e : Edge (rep (.ord a)) (spin t s (rep (.add b hb))) c) : c = 0 ∧ a = gz t s b := by
  have e1 := edge_eq e
  have e0 := congrArg (fun x => x.atPos none) e1
  have c0 : (rep (.ord a)).atPos (some c) = none := by
    simp only [exch, swap] at e0
    rw [← e0]; exact spin_none t s _ rfl
  have := Option.some.inj ((rep (.ord a)).inj _ _ (c0.trans (rep_ord a).symm))
  subst this
  refine ⟨rfl, ?_⟩
  simp only [rep, exch_exch] at e1
  rw [spin_big] at e1
  exact (big_inj e1).symm

/-- Exact quotient adjacency: every star edge between two translates comes from a `Step`,
with the voltage determined modulo m. -/
theorem edge_step {t : Board k} (h : Small t) {q q' : QV k} {s : Int} {c}
    (e : Edge (rep q) (spin t s (rep q')) c) :
    ∃ s', Step t q q' s' ∧ s' % ((k+1 : Nat):Int) = s % ((k+1 : Nat):Int) := by
  cases q with
  | ord a =>
    cases q' with
    | add b hb =>
      obtain ⟨_, rfl⟩ := ord_add hb e
      exact ⟨s, .up b hb s, rfl⟩
    | ord b =>
      have e1 := edge_eq e
      by_cases hc : c = 0
      · subst hc
        have := spin_none' t s _ (by rw [e1]; exact rep_ord a)
        rw [rep_ord_none] at this; cases this
      · have z0 := marker_zero t _ s none rfl (rep_ord b) (by
          rw [e1]; change (rep (.ord a)).atPos (swap c (some 0)) = none
          rw [swap_zero hc]; exact rep_ord a)
        obtain ⟨j, rfl⟩ : ∃ j : Fin k, c = j.succ := by
          have hv : c.val ≠ 0 := fun e => hc (Fin.ext e)
          exact ⟨⟨c.val-1, by omega⟩, by apply Fin.ext; simp; omega⟩
        rw [spin_zero t s z0] at e1
        have e2 := edge_eq (flat_edge (edge_exch j a))
        simp only [rep] at e1
        rw [← e2] at e1
        have e3 := congrArg (exch 0) e1
        rw [exch_exch, exch_exch] at e3
        refine ⟨0, .flat a b j ?_, by rw [z0]; simp⟩
        rw [big_inj e3]; exact edge_exch j a
  | add a ha =>
    cases q' with
    | ord b =>
      have e1 := edge_symm (spin_edge t (-s) _ _ _ e)
      rw [spin_add h, spin_zero t (-s + s) (by rw [Int.add_left_neg]; simp)] at e1
      obtain ⟨_, rfl⟩ := ord_add ha e1
      refine ⟨s, ?_, rfl⟩
      have := Step.down (t := t) a ha (-s)
      rwa [Int.neg_neg] at this
    | add b hb =>
      have e0 := congrArg (fun x => x.atPos none) (edge_eq e)
      simp only [exch, swap] at e0
      rw [spin_none t s _ rfl] at e0
      cases (rep (.add a ha)).inj none _ ((big_none a).trans e0)
end P63.Q

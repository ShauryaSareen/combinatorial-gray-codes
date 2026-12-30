import Std
/- Physical binary-line model. All words are stored from left to right. -/
namespace Edits
abbrev W := List Bool
abbrev PredW := W → Prop
abbrev Z (n : Nat) : W := List.replicate n false

-- A window may start at i >= 0 and use r exterior zeros on the right,
-- or start a positions before the board and use a exterior zeros on the left.
-- We only use this predicate for target length <= board length.
def Reads (x w : W) : Prop :=
  (∃ i r s, x.drop i ++ Z r = w ++ s) ∨
  (∃ a s, Z a ++ x = w ++ s)

def Flip (x y : W) : Prop :=
  ∃ p q : W, ∃ b : Bool, x = p ++ b :: q ∧ y = p ++ (!b) :: q

def Legal (B : Nat) (x : W) := x.count true ≤ B

theorem Flip.symm {x y : W} (h : Flip x y) : Flip y x := by
  obtain ⟨p,q,b,rfl,rfl⟩ := h
  exact ⟨p,q,!b,rfl,by simp⟩

theorem Flip.size {x y : W} (h : Flip x y) : y.length = x.length := by
  obtain ⟨p,q,b,rfl,rfl⟩ := h
  simp

theorem Flip.weight {x y : W} (h : Flip x y) : y.count true ≤ x.count true + 1 := by
  obtain ⟨p,q,b,rfl,rfl⟩ := h
  cases b <;> simp <;> omega

theorem legalZero (B n : Nat) : Legal B (Z n) := by
  simp [Legal, Z, List.count_replicate]

theorem legalShort {B : Nat} {x : W} (h : x.length ≤ B) : Legal B x :=
  Nat.le_trans List.count_le_length h

theorem legalBlank {B : Nat} {x : W} (h : x.length ≤ B+1) (e : false ∈ x) :
    Legal B x := by
  unfold Legal
  have c := List.count_le_length (a := true) (l := x)
  have u : x.count true ≠ x.length := by
    intro eq
    have := List.count_eq_length.mp eq false e
    contradiction
  omega

-- Trace stores its exact visited set, including both endpoints.
inductive Trace (B : Nat) (x : W) : W → Nat → PredW → Prop
  | nil : Legal B x → Trace B x x 0 (fun u => u = x)
  | snoc {y z : W} {m : Nat} {v : PredW} :
      Trace B x y m v → Flip y z → Legal B z →
      Trace B x z (m+1) (fun u => v u ∨ u = z)

def Seen (v : PredW) (w : W) : Prop := ∃ x, v x ∧ Reads x w
def Covers (k B m : Nat) : Prop :=
  ∃ y v, Trace B (Z (k+1)) y m v ∧ ∀ w : W, w.length = k → Seen v w

variable {B m n : Nat} {x y z : W} {p q v : PredW}

theorem Trace.size (h : Trace B x y m v) : y.length = x.length := by
  induction h with
  | nil => rfl
  | snoc _ e _ ih => exact e.size.trans ih

theorem Trace.ends (h : Trace B x y m v) : v x ∧ v y ∧ Legal B x ∧ Legal B y := by
  induction h with
  | nil e => exact ⟨rfl, rfl, e, e⟩
  | snoc _ _ e ih => exact ⟨.inl ih.1, .inr rfl, ih.2.2.1, e⟩

theorem Trace.join (a : Trace B x y m p) (b : Trace B y z n q) :
    ∃ r, Trace B x z (m+n) r ∧ ∀ u, p u ∨ q u → r u := by
  induction b with
  | nil =>
    refine ⟨p,a,?_⟩
    rintro u (h|rfl)
    · exact h
    · exact a.ends.2.1
  | @snoc d e i v _ f l ih =>
    obtain ⟨r, t, h⟩ := ih
    refine ⟨_, t.snoc f l, ?_⟩
    rintro u (hu|hu|hu)
    · exact Or.inl (h u (.inl hu))
    · exact Or.inl (h u (.inr hu))
    · exact Or.inr hu

theorem Trace.back (a : Trace B x y m p) :
    ∃ r, Trace B y x m r ∧ ∀ u, p u → r u := by
  induction a with
  | nil h => exact ⟨_, .nil h, fun _ hu => hu⟩
  | @snoc d e i v t f l ih =>
    obtain ⟨r, tr, h⟩ := ih
    obtain ⟨s, ts, g⟩ := ((Trace.nil l).snoc f.symm t.ends.2.2.2).join tr
    rw [Nat.add_comm 1] at ts
    refine ⟨s,ts,?_⟩
    rintro u (hu|hu)
    · exact g u (.inr (h u hu))
    · exact g u (.inl (.inl hu))

-- An at-most budget and a lower specification of required visits.
def Tour (B : Nat) (x y : W) (m : Nat) (p : PredW) : Prop :=
  ∃ d v, Trace B x y d v ∧ d ≤ m ∧ ∀ u, p u → v u

abbrev Loop (B : Nat) (x : W) (m : Nat) (p : PredW) := Tour B x x m p
abbrev VoidW : PredW := fun _ => False

theorem Tour.relax (t : Tour B x y m p) (le : m ≤ n) (imp : ∀ u, q u → p u) :
    Tour B x y n q := by
  obtain ⟨d,v,a,b,c⟩ := t
  exact ⟨d,v,a,Nat.le_trans b le,fun u h => c u (imp u h)⟩

theorem Tour.back (t : Tour B x y m p) : Tour B y x m p := by
  obtain ⟨d,v,a,b,c⟩ := t
  obtain ⟨r,e,h⟩ := a.back
  exact ⟨d,r,e,b,fun u f => h u (c u f)⟩

theorem Tour.join {r : PredW} (a : Tour B x y m p) (b : Tour B y z n q)
    (imp : ∀ u, r u → p u ∨ q u) : Tour B x z (m+n) r := by
  obtain ⟨d,v,t,f,g⟩ := a
  obtain ⟨i,w,s,l,h⟩ := b
  obtain ⟨j,e,k⟩ := t.join s
  refine ⟨_,_,e,Nat.add_le_add f l,fun u hu => k u ?_⟩
  exact (imp u hu).imp (g u) (h u)

theorem Tour.stay (h : Legal B x) (imp : ∀ u, p u → u = x) :
    Loop B x 0 p := ⟨_,_,.nil h, Nat.le_refl _,imp⟩

theorem Tour.step (a : Legal B x) (b : Legal B y) (h : Flip x y) :
    Tour B x y 1 VoidW :=
  ⟨_,_,(.snoc (.nil a) h b),Nat.le_refl _,fun _ h => False.elim h⟩

theorem Tour.wrap (t : Tour B x y m p) (a : Loop B y n q) :
    Loop B x (m+n+m) q :=
  (t.join (r:=q) a (fun _ h => .inr h)).join t.back (fun _ h => .inl h)

theorem Tour.ending (t : Tour B x y m p) : Tour B x y m (fun u => u=y) := by
  obtain ⟨d,v,a,b,_⟩ := t
  exact ⟨_,_,a,b,fun _ eq => eq.symm ▸ a.ends.2.1⟩

-- A generic write, once per one. Write from right to left.
theorem setup (p w : W) (h : Legal B (p ++ w)) :
    Tour B (p ++ Z w.length) (p ++ w) (w.count true) VoidW := by
  induction w generalizing p with
  | nil => exact Tour.stay h (fun _ e => False.elim e)
  | cons b w ih =>
    have e : Legal B (p ++ [false] ++ w) := by
      unfold Legal at *
      cases b <;> simp at * <;> omega
    have a := ih (p ++ [false]) e
    simp only [List.append_assoc, List.singleton_append] at a e
    rw [List.length_cons, show Z (w.length+1) = false :: Z w.length from rfl]
    cases b with
    | false => simpa [List.count_cons] using a
    | true =>
      have s := Tour.step e h ⟨p,w,false,rfl,rfl⟩
      simpa [List.count_cons] using (a.join (r:=VoidW) s (fun _ t => .inl t))

theorem write (h : Legal B x) : Tour B (Z x.length) x (x.count true) VoidW := by
  simpa using setup [] x (B:=B) (by simpa using h)

theorem direct (h : Legal B x) (hl : x.length = n) :
    Loop B (Z n) (2*n) (fun u => u=x) := by
  subst n
  have a := (write h).ending
  have b := a.join (r:=fun u => u=x) a.back (fun _ hu => .inl hu)
  have e := List.count_le_length (a:=true) (l:=x)
  exact b.relax (by omega) (fun _ hu => hu)

-- Small binomial coefficients via Pascal recurrence.
def C2 : Nat → Nat
  | 0 => 0
  | n+1 => C2 n + n
def C3 : Nat → Nat
  | 0 => 0
  | n+1 => C3 n + C2 n
def C4 : Nat → Nat
  | 0 => 0
  | n+1 => C4 n + C3 n

-- Number of length-k words with an arbitrary predicate.
noncomputable def num : Nat → PredW → Nat := by
  classical
  exact Nat.rec (fun p => if p [] then 1 else 0)
    (fun _ f p => f (fun w => p (false::w)) + f (fun w => p (true::w)))

theorem num_zero (p : PredW) [Decidable (p [])] : num 0 p = if p [] then 1 else 0 := by
  change @ite Nat (p []) (Classical.propDecidable _) 1 0 = _
  by_cases h : p [] <;> simp [h]

theorem num_succ (i : Nat) (p : PredW) :
    num (i+1) p = num i (fun w => p (false::w)) + num i (fun w => p (true::w)) := rfl

theorem num_mono (h : ∀ w : W, w.length = n → p w → q w) : num n p ≤ num n q := by
  classical
  induction n generalizing p q with
  | zero => rw [num_zero,num_zero]; have := h [] rfl; split <;> simp_all
  | succ n ih =>
    rw [num_succ,num_succ]
    exact Nat.add_le_add (ih (fun w e => h _ (by simp [e]))) (ih (fun w e => h _ (by simp [e])))

theorem num_split (h : ∀ w : W, w.length = n → v w → p w ∨ q w) :
    num n v ≤ num n p + num n q := by
  classical
  induction n generalizing p q v with
  | zero =>
    rw [num_zero,num_zero,num_zero]
    have := h [] rfl
    split <;> split <;> split <;> first | omega | grind
  | succ n ih =>
    rw [num_succ,num_succ,num_succ]
    have H (b : Bool) := ih (p:=fun w => p (b::w)) (q:=fun w => q (b::w))
      (v:=fun w => v (b::w)) (fun w e => h _ (by simp [e]))
    have := H true
    have := H false
    omega

theorem num_none (h : ∀ w : W, w.length = n → ¬p w) : num n p = 0 := by
  classical
  induction n generalizing p with
  | zero => simp [num_zero,h [] rfl]
  | succ n ih =>
    rw [num_succ, ih (p:=fun w => p (false::w)) (by intro w e; exact h _ (by simp [e])),
      ih (p:=fun w => p (true::w)) (by intro w e; exact h _ (by simp [e]))]

theorem num_one (h : ∀ w : W, w.length = n → p w → w = x) : num n p ≤ 1 := by
  classical
  induction n generalizing x p with
  | zero => rw [num_zero]; split <;> omega
  | succ n ih =>
    rw [num_succ]
    cases x with
    | nil =>
      rw [num_none (p:=fun w => p (false::w)) (by intro w e hw; cases h _ (by simp [e]) hw),
          num_none (p:=fun w => p (true::w)) (by intro w e hw; cases h _ (by simp [e]) hw)]
      exact Nat.zero_le _
    | cons b x =>
      cases b
      · rw [num_none (p:=fun w => p (true::w)) (by intro w e hw; cases h _ (by simp [e]) hw)]
        exact ih (x:=x) (fun w e hw => (List.cons.inj (h _ (by simp [e]) hw)).2)
      · rw [num_none (p:=fun w => p (false::w)) (by intro w e hw; cases h _ (by simp [e]) hw), Nat.zero_add]
        exact ih (x:=x) (fun w e hw => (List.cons.inj (h _ (by simp [e]) hw)).2)

end Edits

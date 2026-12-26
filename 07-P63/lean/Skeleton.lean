import Frame
/-! Splitting a Hamilton cycle of X, read in the better of its two directions. -/
namespace Frame
variable {X : Type} {R : X → X → Prop} {par : X → Bool}

theorem ch_cons {a : X} {l : List X} : Ch R (a :: l) ↔ (∀ b, l.head? = some b → R a b) ∧ Ch R l := by
  cases l <;> simp [Ch]
theorem ch_append {l r : List X} : Ch R (l ++ r) ↔
    Ch R l ∧ Ch R r ∧ ∀ a b, l.getLast? = some a → r.head? = some b → R a b := by
  induction l with
  | nil => simp [Ch]
  | cons a l ih =>
    rw [List.cons_append, ch_cons, ch_cons, ih]
    cases l with
    | nil =>
      constructor
      · rintro ⟨h, -, h2, -⟩; exact ⟨⟨by simp, trivial⟩, h2, fun _ b e => by simp at e; subst e; exact h b⟩
      · rintro ⟨-, h2, h⟩; exact ⟨fun b => h a b rfl, trivial, h2, by simp⟩
    | cons b l => simp [List.getLast?_cons_cons]; constructor <;> (intro h; simp_all)
theorem ch_reverse (sy : ∀ a b, R a b → R b a) {l : List X} (h : Ch R l) : Ch R l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [ch_cons] at h
    rw [List.reverse_cons, ch_append]
    refine ⟨ih h.2, trivial, ?_⟩
    intro b c hb hc
    simp at hc; subst hc
    rw [List.getLast?_reverse] at hb
    exact sy _ _ (h.1 b hb)
theorem ch_par (fl : ∀ a b, R a b → par b = !par a) : ∀ {l : List X} {a b : X}, Ch R l →
    l.head? = some a → l.getLast? = some b → (par b = par a ↔ l.length % 2 = 1)
| [], _, _, _, h, _ => by simp at h
| [_], _, _, _, rfl, h => by simp at h; subst h; simp
| c::d::l, _, b, h, rfl, hb => by
    have := ch_par fl (l := d::l) (a := d) (b := b) h.2 rfl (by simpa [List.getLast?_cons_cons] using hb)
    rw [fl _ _ h.1] at this
    simp only [List.length_cons] at *
    cases hc : par c <;> cases hd : par b <;> simp [hc, hd] at this ⊢ <;> omega

/-- The data that `assemble` needs. -/
def Skel (R : X → X → Prop) (par : X → Bool) (xs : List X) (x w : X) (N : Nat) : Prop :=
  ∃ x' e f s F S, xs.Perm ([x,x',w,e] ++ F ++ S) ∧ R x x' ∧ R e w ∧ R w f ∧
    F.head? = some f ∧ Ch R F ∧ F.length % 2 = 0 ∧ 4 ≤ F.length ∧
    S.head? = some s ∧ Ch R S ∧ S.length % 2 = 0 ∧ N ≤ S.length ∧ par s = par x

/-- One direction: the long arc `P` comes first. `N ≥ 1` keeps `S` nonempty. -/
theorem skel_long (sy : ∀ a b, R a b → R b a) (fl : ∀ a b, R a b → par b = !par a)
    {xs P T : List X} {x w : X} {N : Nat} (hN : 1 ≤ N) (perm : xs.Perm (x :: P ++ w :: T))
    (c : Ch R (x :: P ++ w :: T)) (cl : ∀ b, (x :: P ++ w :: T).getLast? = some b → R b x)
    (pw : par w = !par x) (nP : P ≠ []) (nT : T ≠ []) (even : xs.length % 2 = 0)
    (long : N + 4 ≤ P.length) : Skel R par xs x w N := by
  have len := perm.length_eq
  simp only [List.length_append, List.length_cons] at len
  rw [ch_append] at c
  obtain ⟨c1,c2,c3⟩ := c
  rw [ch_cons] at c1 c2
  obtain ⟨u, P1, rfl⟩ : ∃ u P1, P = u :: P1 := by cases P <;> simp_all
  -- split off the last element of P
  obtain ⟨P2, e, he⟩ : ∃ P2 e, u :: P1 = P2 ++ [e] :=
    ⟨_, _, (List.dropLast_concat_getLast (by simp)).symm⟩
  have hew : R e w := c3 e w (by rw [he]; simp [List.getLast?_cons]) rfl
  have hxu : R x u := c1.1 u rfl
  have cP := c1.2
  -- P has even length
  have pP : (u :: P1).length % 2 = 0 := by
    have := ch_par fl cP (a := u) (b := e) rfl (by rw [he]; simp)
    have h1 := fl _ _ hew
    have h2 := fl _ _ hxu
    have : ¬ (u :: P1).length % 2 = 1 := by
      rw [← this]; intro h; rw [h, h2, pw] at h1; cases hh : par x <;> simp [hh] at h1
    omega
  obtain ⟨f, T1, rfl⟩ : ∃ f T1, T = f :: T1 := by cases T <;> simp_all
  have hwf : R w f := c2.1 f rfl
  by_cases h4 : 4 ≤ (f :: T1).length
  · -- x' = u, F = T, S = middle of P
    obtain ⟨P3, rfl⟩ : ∃ P3, P2 = u :: P3 := by
      cases P2 with
      | nil => rw [he] at long; simp at long
      | cons a t => simp at he; exact ⟨t, by rw [he.1]⟩
    rw [he] at cP
    simp only [List.cons_append, List.cons.injEq, true_and] at he
    subst he
    obtain ⟨s, P4, rfl⟩ : ∃ s P4, P3 = s :: P4 := by
      cases P3 with
      | nil => simp at long
      | cons a t => exact ⟨a, t, rfl⟩
    have cS := (ch_append.1 (ch_cons.1 cP).2).1
    have hus : R u s := (ch_cons.1 cP).1 s rfl
    refine ⟨u, e, f, s, f::T1, s::P4, ?_, hxu, hew, hwf, rfl, c2.2, ?_, h4, rfl, cS, ?_, ?_, ?_⟩
    · refine perm.trans ?_
      classical
      rw [List.perm_iff_count]; intro q
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    · simp at * <;> omega
    · simp at * <;> omega
    · simp at * <;> omega
    · rw [fl _ _ hus, fl _ _ hxu]; simp
  · -- T = [e', x']
    obtain ⟨y, rfl⟩ : ∃ y, T1 = [y] := by
      match T1, h4 with
      | [], _ => simp at * <;> omega
      | [y], _ => exact ⟨y, rfl⟩
      | [_,_], _ => simp at * <;> omega
      | _::_::_::_, h => simp at h
    have hyx : R y x := cl y (by simp [List.getLast?_append, List.getLast?_cons])
    have cr := ch_reverse sy cP
    have hr : (u :: P1).reverse.head? = some e := by rw [he]; simp
    have hlr : (u :: P1).reverse.length = (u :: P1).length := List.length_reverse
    have pr := (List.reverse_perm (u :: P1))
    generalize (u :: P1).reverse = r at *
    match r, hr, cr, hlr, pr with
    | e::r1::r2::r3::s::r, rfl, cr, hlr, pr =>
      have ⟨a1,a2,a3,a4,a5⟩ := cr
      refine ⟨y, f, e, s, [e,r1,r2,r3], s::r, ?_, sy _ _ hyx, sy _ _ hwf, sy _ _ hew, rfl,
        ⟨a1,a2,a3,trivial⟩, by simp, by simp, rfl, a5, ?_, ?_, ?_⟩
      · refine perm.trans ?_
        classical
        rw [List.perm_iff_count] at pr ⊢; intro q
        have := pr q
        simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
      · simp only [List.length_cons] at *; omega
      · simp only [List.length_cons] at *; omega
      · rw [fl _ _ a4, fl _ _ a3, fl _ _ a2, fl _ _ a1, fl _ _ (sy _ _ hew), pw]; simp
    | [], hr, _, _, _ => simp at hr
    | [_], _, _, h, _ | [_,_], _, _, h, _ | [_,_,_], _, _, h, _ | [_,_,_,_], _, _, h, _ =>
      simp only [List.length_cons, List.length_nil] at h long; omega

/-- A Hamilton cycle of X, with `w` of the other parity and not next to `x`. -/
theorem skel (sy : ∀ a b, R a b → R b a) (fl : ∀ a b, R a b → par b = !par a)
    {xs l : List X} {x w : X} {N : Nat} (hN : 1 ≤ N) (perm : xs.Perm (x :: l))
    (c : Ch R (x :: l)) (cl : ∀ b, (x :: l).getLast? = some b → R b x)
    (hw : w ∈ x :: l) (pw : par w = !par x) (nadj : ¬ R x w) (even : xs.length % 2 = 0)
    (long : 2*N + 10 ≤ xs.length) : Skel R par xs x w N := by
  have hne : w ≠ x := by rintro rfl; cases h : par w <;> simp [h] at pw
  obtain ⟨P, T, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hw).resolve_left hne)
  have len := perm.length_eq
  simp only [List.length_append, List.length_cons] at len
  have nP : P ≠ [] := by rintro rfl; exact nadj c.1
  have nT : T ≠ [] := by rintro rfl; exact nadj (sy _ _ (cl w (by simp [List.getLast?_cons])))
  by_cases h : T.length ≤ P.length
  · exact skel_long sy fl hN perm c cl pw nP nT even (by omega)
  · -- reverse
    have rv : (P ++ w :: T).reverse = T.reverse ++ w :: P.reverse := by simp
    refine skel_long (P := T.reverse) (T := P.reverse) sy fl hN ?_ ?_ ?_ pw (by simpa) (by simpa) even
      (by simp; omega)
    · refine perm.trans ?_
      rw [List.cons_append, ← rv]
      exact ((List.reverse_perm _).symm).cons x
    · rw [List.cons_append, ← rv, ch_cons]
      refine ⟨?_, ch_reverse sy (ch_cons.1 c).2⟩
      intro b hb
      rw [List.head?_reverse] at hb
      refine sy _ _ (cl b ?_)
      rw [List.getLast?_cons, hb]; rfl
    · intro b hb
      rw [List.cons_append, ← rv] at hb
      rw [List.getLast?_cons, List.getLast?_reverse] at hb
      cases hh : (P ++ w :: T).head? with
      | none => simp at hh
      | some d =>
        rw [hh] at hb; simp at hb; subst hb
        exact sy _ _ ((ch_cons.1 c).1 _ hh)
end Frame
#print axioms Frame.skel

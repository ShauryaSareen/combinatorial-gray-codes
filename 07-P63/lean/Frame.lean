import Std
set_option linter.unusedSimpArgs false
/-!
# One quotient cycle from one Hamilton cycle of X (abstract part)

`Q` is the set of quotient vertices, `X` the index set. `St p q s` is a step of
voltage `s`. For `u : X`, `A u`, `H u`, `B u`, `C u` are the vertices A_u, H_u, B_u, C_u
and `D j u` is D_{j,u} for the remaining layers. Nothing here mentions permutations.
-/
namespace Frame
variable {X Q : Type}

/-- `Seg St p l q v`: the list `l` is a walk from `p` to `q` of total voltage `v`. -/
inductive Seg (St : Q → Q → Int → Prop) : Q → List Q → Q → Int → Prop
| one (p) : Seg St p [p] p 0
| cons {p r q l s v} (e : St p r s) (h : Seg St r l q v) : Seg St p (p :: l) q (s+v)

variable {St : Q → Q → Int → Prop}
theorem Seg.join {p l q v r s l' z v' w} (h : Seg St p l q v) (e : St q r s)
    (h' : Seg St r l' z v') (hw : w = v+s+v') : Seg St p (l ++ l') z w := by
  subst hw
  induction h with
  | one p =>
    have := Seg.cons e h'
    rw [Int.zero_add]; exact this
  | cons e' _ ih =>
    have := Seg.cons e' (ih e)
    simp only [Int.add_assoc] at *; exact this
theorem Seg.c {p r q l s v w} (e : St p r s) (h : Seg St r l q v) (hw : w = s+v) :
    Seg St p (p :: l) q w := hw ▸ Seg.cons e h

/-- Consecutive entries are related. -/
def Ch (R : X → X → Prop) : List X → Prop
| a :: b :: l => R a b ∧ Ch R (b :: l)
| _ => True

structure Data (St : Q → Q → Int → Prop) (R : X → X → Prop) (par : X → Bool)
    (A H B C : X → Q) : Prop where
  symm : ∀ a b, R a b → R b a
  flip : ∀ a b, R a b → par b = !par a
  ah : ∀ a, St (A a) (H a) 0
  ha : ∀ a, St (H a) (A a) 0
  hb : ∀ a, St (H a) (B a) (-1)
  bh : ∀ a, St (B a) (H a) 1
  ac : ∀ a, St (A a) (C a) 0
  ca : ∀ a, St (C a) (A a) 0
  bb : ∀ a b, R a b → St (B a) (B b) 0
  cc : ∀ a b, R a b → St (C a) (C b) 0

variable {R : X → X → Prop} {par : X → Bool} {A H B C : X → Q}

section
variable (d : Data St R par A H B C)
include d

/-- Entry at `A`, exit at `B`. -/
theorem dn {a q l v w} {r : Q} {s} (e : St (B a) r s) (h : Seg St r l q v) (hw : w = -1 + s + v) :
    Seg St (A a) (A a :: H a :: B a :: l) q w :=
  .c (d.ah a) (.c (d.hb a) (.c e h rfl) rfl) (by omega)
/-- Entry at `B`, exit at `A`. -/
theorem up {a q l v w} {r : Q} {s} (e : St (A a) r s) (h : Seg St r l q v) (hw : w = 1 + s + v) :
    Seg St (B a) (B a :: H a :: A a :: l) q w :=
  .c (d.bh a) (.c (d.ha a) (.c e h rfl) rfl) (by omega)
theorem upEnd (a) : Seg St (B a) [B a, H a, A a] (A a) 1 :=
  .c (d.bh a) (.c (d.ha a) (.one _) rfl) (by omega)

/-- T(F). -/
theorem tail : ∀ (n : Nat) (F : List X) (a : X), F.length = 2*n+4 → F.head? = some a → Ch R F →
    ∃ l e, Seg St (A a) l (A e) 0 ∧ par e = par a ∧
      l.Perm (F.map A ++ F.map H ++ F.map B ++ F.tail.map C)
| 0, [a,b,c,f], _, _, rfl, h => by
    obtain ⟨h1,h2,h3,-⟩ := h
    refine ⟨_, c, dn d (d.bb a b h1) (up d (d.ac b) (.c (d.cc b c h2) (.c (d.cc c f h3)
      (.c (d.ca f) (dn d (d.bb f c (d.symm _ _ h3)) (upEnd d c) rfl) rfl) rfl) rfl) rfl) rfl, ?_, ?_⟩
    · rw [d.flip _ _ h2, d.flip _ _ h1]; simp
    · classical
      rw [List.perm_iff_count]; intro q
      simp only [List.count_append, List.map, List.count_cons, List.count_nil, List.tail]
      omega
| n+1, a::b::c::F, _, hl, rfl, h => by
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨l,e,s,pe,pp⟩ := tail n (c::F) c (by simp at hl ⊢; omega) rfl h3
    refine ⟨_, e, dn d (d.bb a b h1) (up d (d.ac b) (.c (d.cc b c h2) (.c (d.ca c) s rfl) rfl) rfl) rfl, ?_, ?_⟩
    · rw [pe, d.flip _ _ h2, d.flip _ _ h1]; simp
    · classical
      rw [List.perm_iff_count] at pp ⊢; intro q
      have := pp q
      simp only [List.count_append, List.map, List.count_cons, List.count_nil, List.tail] at this ⊢
      omega
| 0, [], _, hl, _, _ => by simp at hl
| 0, [_], _, hl, _, _ => by simp at hl
| 0, [_,_], _, hl, _, _ => by simp at hl
| 0, [_,_,_], _, hl, _, _ => by simp at hl
| 0, _::_::_::_::_::_, _, hl, _, _ => by simp at hl
| n+1, [], _, hl, _, _ => by simp at hl
| n+1, [_], _, hl, _, _ => by simp at hl
| n+1, [_,_], _, hl, _, _ => by simp at hl

def full (A H B C : X → Q) (G : List X) : List Q := G.map A ++ G.map H ++ G.map B ++ G.map C

/-- The inner block of a path. -/
theorem inner (n : Nat) (G : List X) (a : X) (hl : G.length = 2*n+6) (hh : G.head? = some a)
    (h : Ch R G) : ∃ l b e, Seg St (A b) l (A e) 0 ∧ par b = !par a ∧ par e = par a ∧
      l.Perm (full A H B C G) := by
  match G, hh, hl, h with
  | a::b::c::G, rfl, hl, ⟨h1,h2,h3⟩ =>
    obtain ⟨l,e,s,pe,pp⟩ := tail d n (c::G) c (by simp at hl ⊢; omega) rfl h3
    refine ⟨_, b, e, dn d (d.bb b a (d.symm _ _ h1)) (up d (d.ac a) (.c (d.cc a b h1)
      (.c (d.cc b c h2) (.c (d.ca c) s rfl) rfl) rfl) rfl) rfl, d.flip _ _ h1, ?_, ?_⟩
    · rw [pe, d.flip _ _ h2, d.flip _ _ h1]; simp
    · classical
      rw [List.perm_iff_count] at pp ⊢; intro q
      have := pp q
      simp only [full, List.count_append, List.map, List.count_cons, List.count_nil, List.tail] at this ⊢
      omega
  | [_], rfl, hl, _ => simp at hl
  | [_,_], rfl, hl, _ => simp at hl

variable {J : Type} (D : J → X → Q) (xs : List X)
  (ad : ∀ j a, St (A a) (D j a) 0) (da : ∀ j a, St (D j a) (A a) 0)
  (lace : ∀ j a b, par b = !par a → ∃ l, Seg St (D j a) l (D j b) 0 ∧ l.Perm (xs.map (D j)))
include ad da lace

/-- One spanning layer path and one inner block for each layer in the list. -/
theorem absorb : ∀ (js : List J) (j : J) (S : List X) (a s : X), S.head? = some s → par s = par a →
    Ch R S → S.length % 2 = 0 → 6 * (js.length+1) ≤ S.length →
    ∃ l e, Seg St (D j a) l (A e) 0 ∧ par e = par a ∧
      l.Perm (full A H B C S ++ (j::js).flatMap fun j => xs.map (D j))
| [], j, S, a, s, hs, ps, h, he, hl => by
    obtain ⟨l,b,e,g,pb,pe,pp⟩ := inner d ((S.length-6)/2) S s (by simp at hl; omega) hs h
    obtain ⟨l',g',pp'⟩ := lace j a b (by rw [pb, ps])
    refine ⟨l' ++ l, e, g'.join (da j b) g rfl, by rw [pe, ps], ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (pp'.append pp).trans List.perm_append_comm
| i::js, j, S, a, s, hs, ps, h, he, hl => by
    match S, hs, h, he, hl with
    | s::s1::s2::s3::s4::s5::s6::S, rfl, ⟨h1,h2,h3,h4,h5,h6,h7⟩, he, hl =>
      obtain ⟨l,b,e,g,pb,pe,pp⟩ := inner d 0 [s,s1,s2,s3,s4,s5] s rfl rfl ⟨h1,h2,h3,h4,h5,trivial⟩
      obtain ⟨l',g',pp'⟩ := lace j a b (by rw [pb, ps])
      obtain ⟨l2,e2,g2,p2,pp2⟩ := absorb js i (s6::S) e s6 rfl
        (by rw [pe, d.flip _ _ h6, d.flip _ _ h5, d.flip _ _ h4, d.flip _ _ h3, d.flip _ _ h2,
              d.flip _ _ h1]; simp) h7
        (by simp at he ⊢; omega) (by simp at hl ⊢; omega)
      refine ⟨l' ++ (l ++ l2), e2, g'.join (da j b) (g.join (ad i e) g2 rfl) rfl,
        by rw [p2, pe, ps], ?_⟩
      refine (pp'.append (pp.append pp2)).trans ?_
      classical
      rw [List.perm_iff_count]; intro q
      simp only [full, List.count_append, List.map, List.count_cons, List.count_nil, List.flatMap_cons]
      omega
    | [], hs, _, _, _ => simp at hs
    | [_], _, _, _, hl | [_,_], _, _, _, hl | [_,_,_], _, _, _, hl | [_,_,_,_], _, _, _, hl
    | [_,_,_,_,_], _, _, _, hl | [_,_,_,_,_,_], _, _, _, hl => simp at hl; omega

/-- The whole cycle, opened at `B x`. The closing step is `B x' → B x`, of voltage 0. -/
theorem assemble (js : List J) (j j2 : J) (x x' w e f s z : X) (F S : List X)
    (perm : xs.Perm ([x,x',w,e] ++ F ++ S))
    (hx : R x x') (he : R e w) (hf : R w f)
    (F0 : F.head? = some f) (cF : Ch R F) (eF : F.length % 2 = 0) (lF : 4 ≤ F.length)
    (S0 : S.head? = some s) (cS : Ch R S) (eS : S.length % 2 = 0) (lS : 6*(js.length+1) ≤ S.length)
    (ps : par s = par x) (pw : par w = !par x) (pz : par z = !par x)
    (bw : St (B x) (A w) 0) (zx : St (D j2 z) (H x) 2) :
    ∃ l, Seg St (B x) l (B x') 1 ∧ St (B x') (B x) 0 ∧
      l.Perm (full A H B C xs ++ (j2::j::js).flatMap fun j => xs.map (D j)) := by
  have pf : par f = par x := by rw [d.flip _ _ hf, pw]; simp
  obtain ⟨l1,e1,g1,p1,q1⟩ := tail d ((F.length-4)/2) F f (by omega) F0 cF
  obtain ⟨l2,e2,g2,p2,q2⟩ := absorb d D xs ad da lace js j S e1 s S0 (by rw [ps,p1,pf]) cS eS lS
  obtain ⟨l3,g3,q3⟩ := lace j2 e2 z (by rw [pz,p2,p1,pf])
  have last : Seg St (H x) [H x, A x, C x, C x', A x', H x', B x'] (B x') (-1) :=
    .c (d.ha x) (.c (d.ac x) (.c (d.cc _ _ hx) (.c (d.ca x') (.c (d.ah x') (.c (d.hb x') (.one _)
      rfl) rfl) rfl) rfl) rfl) (by omega)
  have mid := g1.join (ad j e1) (g2.join (ad j2 e2) (g3.join zx last rfl) rfl) rfl
  refine ⟨_, .c bw (dn d (d.bb w e (d.symm _ _ he)) (up d (d.ac e) (.c (d.cc _ _ he)
    (.c (d.cc _ _ hf) (.c (d.ca f) mid rfl) rfl) rfl) rfl) rfl) (by omega),
    d.bb _ _ (d.symm _ _ hx), ?_⟩
  obtain ⟨F', rfl⟩ : ∃ F', F = f :: F' := by cases F <;> simp_all
  have pa := (perm.map A).append ((perm.map H).append ((perm.map B).append (perm.map C)))
  classical
  rw [List.perm_iff_count] at *; intro q
  have := q1 q; have := q2 q; have := q3 q; have := pa q
  simp only [full, List.count_append, List.map, List.count_cons, List.count_nil, List.tail,
    List.flatMap_cons, List.map_append] at *
  omega
end
end Frame
#print axioms Frame.assemble

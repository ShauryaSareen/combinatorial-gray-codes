import LaceFour
/-! Elementary facts on swaps, regions and lists, then the four-letter case. -/
set_option linter.unusedSectionVars false
namespace Lace
section lists
variable {V V' : Type}

theorem chain_append {E : V → V → Prop} : ∀ {p q : List V}, Chain E p → Chain E q →
    (∀ a b, p.getLast? = some a → q.head? = some b → E a b) → Chain E (p ++ q)
  | [], _, _, hq, _ => hq
  | [a], [], _, _, _ => trivial
  | [a], b :: t, _, hq, h => ⟨h a b rfl rfl, hq⟩
  | a :: b :: t, q, hp, hq, h =>
    ⟨hp.1, chain_append (p := b :: t) hp.2 hq (by simpa [List.getLast?_cons_cons] using h)⟩

theorem chain_mono {E F : V → V → Prop} (h : ∀ a b, E a b → F a b) :
    ∀ {p : List V}, Chain E p → Chain F p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hp => ⟨h _ _ hp.1, chain_mono h hp.2⟩

theorem pairs_append : ∀ (p q : List V), p.length % 2 = 0 → pairs (p ++ q) = pairs p ++ pairs q
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: t, q, h => by
    have := pairs_append t q (by simp at h; omega)
    simp [pairs, this]

theorem pairs_map (f : V → V') : ∀ p : List V, pairs (p.map f) = (pairs p).map (fun e => (f e.1, f e.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [pairs, pairs_map f t]

/-- Odd edges by index. -/
theorem mem_pairs {a b : V} : ∀ {p : List V},
    (a, b) ∈ pairs p ↔ ∃ i, p[2*i]? = some a ∧ p[2*i+1]? = some b
  | [] => by simp [pairs]
  | [x] => by simp [pairs]
  | x :: y :: t => by
    rw [pairs, List.mem_cons, mem_pairs (p := t)]
    constructor
    · rintro (h | ⟨i, h⟩)
      · cases h; exact ⟨0, rfl, rfl⟩
      · exact ⟨i+1, by simpa [Nat.mul_add] using h⟩
    · rintro ⟨i, h⟩
      cases i with
      | zero => left; simp at h; rw [h.1, h.2]
      | succ i => right; exact ⟨i, by simpa [Nat.mul_add] using h⟩

theorem nodup_map {f : V → V'} : ∀ {p : List V}, p.Nodup →
    (∀ x, x ∈ p → ∀ y, y ∈ p → f x = f y → x = y) → (p.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, h, i => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    refine ⟨?_, nodup_map h.2 fun x hx y hy => i x (.tail _ hx) y (.tail _ hy)⟩
    intro m
    obtain ⟨y, hy, e⟩ := List.mem_map.1 m
    exact h.1 (i y (.tail _ hy) a (.head _) e ▸ hy)

theorem nodup_of_map {f : V → V'} : ∀ {p : List V}, (p.map f).Nodup → p.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun m => h.1 (List.mem_map.2 ⟨a, m, rfl⟩), nodup_of_map h.2⟩

theorem snoc_of_last : ∀ {p : List V} {z : V}, p.getLast? = some z → p.dropLast ++ [z] = p
  | [], _, h => by simp at h
  | [a], z, h => by simp at h; simp [h]
  | a :: b :: t, z, h => by
    have := snoc_of_last (p := b :: t) (z := z) (by simpa [List.getLast?_cons_cons] using h)
    simpa using this

/-- On a list whose image has no repetition the map is injective. -/
theorem inj_of_nodup {f : V → V'} : ∀ {p : List V}, (p.map f).Nodup →
    ∀ x, x ∈ p → ∀ y, y ∈ p → f x = f y → x = y
  | [], _, _, h, _, _, _ => by simp at h
  | a :: t, n, x, hx, y, hy, e => by
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
    · rw [hx, hy]
    · exact absurd (List.mem_map.2 ⟨y, hy, e.symm.trans (congrArg f hx)⟩) n.1
    · exact absurd (List.mem_map.2 ⟨x, hx, e.trans (congrArg f hy)⟩) n.1
    · exact inj_of_nodup n.2 x hx y hy e
end lists

section swaps
variable {P L : Type} [DecidableEq P] {c : P} {A : List P}

@[simp] theorem sw_c (c i : P) (x : P → L) : sw c i x c = x i := by simp [sw]
@[simp] theorem sw_i (c i : P) (x : P → L) : sw c i x i = x c := by
  by_cases h : i = c <;> simp [sw, h]
theorem sw_ne (c i p : P) (x : P → L) (h : p ≠ c) (g : p ≠ i) : sw c i x p = x p := by
  simp [sw, h, g]
theorem sw_sw (c i : P) (x : P → L) : sw c i (sw c i x) = x := by
  funext p
  by_cases h : p = c
  · subst h; simp
  · by_cases g : p = i
    · subst g; simp
    · rw [sw_ne _ _ _ _ h g, sw_ne _ _ _ _ h g]

theorem adj_symm {x y : P → L} (h : Adj c A x y) : Adj c A y x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, (sw_sw c i x).symm⟩

theorem region_refl (u : P → L) : Region c A u u := ⟨fun _ _ => rfl, .refl _⟩
theorem region_symm {u v : P → L} (h : Region c A u v) : Region c A v u :=
  ⟨fun p hp => (h.1 p hp).symm, h.2.symm⟩
theorem region_trans {u v w : P → L} (h : Region c A u v) (g : Region c A v w) : Region c A u w :=
  ⟨fun p hp => (g.1 p hp).trans (h.1 p hp), g.2.trans h.2⟩

theorem region_sw (nd : (c :: A).Nodup) (x : P → L) {i : P} (hi : i ∈ A) :
    Region c A x (sw c i x) := by
  constructor
  · intro p hp
    simp only [List.mem_cons, not_or] at hp
    exact sw_ne _ _ _ _ hp.1 (fun e => hp.2 (e ▸ hi))
  · have pa : (c :: A).Perm (c :: i :: A.erase i) := (List.perm_cons_erase hi).cons c
    have nd' := pa.nodup nd
    refine (pa.map _).trans (.trans ?_ (pa.map _).symm)
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd'
    have : (A.erase i).map (sw c i x) = (A.erase i).map x := by
      apply List.map_congr_left
      intro p hp
      exact sw_ne _ _ _ _ (fun e => nd'.1.2 (e ▸ hp)) (fun e => nd'.2.1 (e ▸ hp))
    simp only [List.map_cons, sw_c, sw_i, this]
    exact .swap _ _ _

/-- Fixing one more leaf. -/
theorem region_layer [DecidableEq L] {u s x : P → L} {h : P} (nd : (c :: A).Nodup) (hh : h ∈ A)
    (hs : Region c A u s) :
    Region c (A.erase h) s x ↔ Region c A u x ∧ x h = s h := by
  have ndA : A.Nodup := (List.nodup_cons.1 nd).2
  have hc : h ≠ c := fun e => (List.nodup_cons.1 nd).1 (e ▸ hh)
  have pa : (c :: A).Perm (h :: c :: A.erase h) :=
    ((List.perm_cons_erase hh).cons c).trans (.swap _ _ _)
  have hn : h ∉ c :: A.erase h := (List.nodup_cons.1 (pa.nodup nd)).1
  have key : x h = s h → ((((c :: A.erase h).map x).Perm ((c :: A.erase h).map s)) ↔
      ((c :: A).map x).Perm ((c :: A).map u)) := by
    intro e
    constructor
    · intro q
      refine (pa.map x).trans (.trans ?_ ((pa.map s).symm.trans hs.2))
      rw [List.map_cons, List.map_cons (f := s), e]
      exact q.cons _
    · intro q
      have := (pa.map x).symm.trans (q.trans (hs.2.symm.trans (pa.map s)))
      rw [List.map_cons, List.map_cons (f := s), e] at this
      exact this.cons_inv
  constructor
  · intro g
    have e := g.1 h hn
    refine ⟨⟨?_, (key e).1 g.2⟩, e⟩
    intro p hp
    rw [← hs.1 p hp]
    exact g.1 p fun m => hp (pa.mem_iff.2 (.tail _ m))
  · rintro ⟨g, e⟩
    refine ⟨?_, (key e).2 g.2⟩
    intro p hp
    by_cases ph : p = h
    · rw [ph, e]
    · have : p ∉ c :: A := fun m => by
        rcases List.mem_cons.1 (pa.mem_iff.1 m) with r | r
        · exact ph r
        · exact hp r
      rw [g.1 p this, hs.1 p this]
end swaps

section four
variable {P L : Type} [DecidableEq P]

def pick (a b c d : L) : Fin 4 → L
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- The word on the actual positions named by a four-letter word. -/
def real (c i j k : P) (u : P → L) (w : W) : P → L := fun p =>
  let U := pick (u c) (u i) (u j) (u k)
  if p = c then U w.1 else if p = i then U w.2.1 else if p = j then U w.2.2.1
  else if p = k then U w.2.2.2 else u p

def leaf (i j k : P) : Fin 3 → P
  | 0 => i | 1 => j | 2 => k

variable {c i j k : P} {u : P → L}

theorem real_start (_nd : [c,i,j,k].Nodup) : real c i j k u start = u := by
  funext p
  simp only [real, start, pick]
  repeat' split
  all_goals simp_all

theorem real_exch (nd : [c,i,j,k].Nodup) (w : W) (e : Fin 3) :
    real c i j k u (exch w e) = sw c (leaf i j k e) (real c i j k u w) := by
  obtain ⟨w0,w1,w2,w3⟩ := w
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at nd
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,h6⟩ := nd
  have g1 := Ne.symm h1; have g2 := Ne.symm h2; have g3 := Ne.symm h3
  have g4 := Ne.symm h4; have g5 := Ne.symm h5; have g6 := Ne.symm h6
  funext p
  match e with
  | 0 | 1 | 2 =>
    by_cases a : p = c <;> by_cases b : p = i <;> by_cases d : p = j <;> by_cases f : p = k <;>
      simp_all [real, exch, sw, leaf]

theorem real_inj (nd : [c,i,j,k].Nodup) (nu : ([c,i,j,k].map u).Nodup) (w w' : W)
    (h : real c i j k u w = real c i j k u w') : w = w' := by
  obtain ⟨w0,w1,w2,w3⟩ := w
  obtain ⟨v0,v1,v2,v3⟩ := w'
  have inj : ∀ a b : Fin 4, pick (u c) (u i) (u j) (u k) a = pick (u c) (u i) (u j) (u k) b → a = b := by
    simp only [List.map, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at nu
    obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,h6⟩ := nu
    have g1 := Ne.symm h1; have g2 := Ne.symm h2; have g3 := Ne.symm h3
    have g4 := Ne.symm h4; have g5 := Ne.symm h5; have g6 := Ne.symm h6
    intro a b
    match a, b with
    | 0,0 | 1,1 | 2,2 | 3,3 => intro; rfl
    | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 =>
      intro h; simp only [pick] at h; contradiction
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at nd
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,h6⟩ := nd
  have g1 := Ne.symm h1; have g2 := Ne.symm h2; have g3 := Ne.symm h3
  have g4 := Ne.symm h4; have g5 := Ne.symm h5; have g6 := Ne.symm h6
  have a0 := inj _ _ (by simpa [real] using congrFun h c)
  have a1 := inj _ _ (by simpa [real, *] using congrFun h i)
  have a2 := inj _ _ (by simpa [real, *] using congrFun h j)
  have a3 := inj _ _ (by simpa [real, *] using congrFun h k)
  rw [a0, a1, a2, a3]

theorem real_onto (nd : [c,i,j,k].Nodup) (nu : ([c,i,j,k].map u).Nodup) (x : P → L)
    (h : Region c [i,j,k] u x) : ∃ w, w ∈ allW ∧ real c i j k u w = x := by
  have get : ∀ p, p ∈ [c,i,j,k] → ∃ a : Fin 4, pick (u c) (u i) (u j) (u k) a = x p := by
    intro p hp
    have := h.2.mem_iff.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
    · exact ⟨3, e.symm⟩
  obtain ⟨a, ha⟩ := get c (by simp)
  obtain ⟨b, hb⟩ := get i (by simp)
  obtain ⟨d, hd⟩ := get j (by simp)
  obtain ⟨e, he⟩ := get k (by simp)
  refine ⟨(a,b,d,e), mem_allW _ _ _ _ ?_, ?_⟩
  · have nx := h.2.symm.nodup nu
    have : [c,i,j,k].map x = [a,b,d,e].map (pick (u c) (u i) (u j) (u k)) := by
      simp [ha,hb,hd,he]
    rw [this] at nx
    exact nodup_of_map nx
  · funext p
    simp only [real, ha, hb, hd, he]
    repeat' split
    all_goals first | (subst_vars; rfl) | skip
    exact (h.1 p (by simp_all)).symm

variable (c i j k u) in
theorem real_chain (nd : [c,i,j,k].Nodup) : ∀ (w : List (Fin 3)) (v : W),
    Chain (Adj c [i,j,k]) ((trace v w).map (real c i j k u))
  | [], _ => trivial
  | e :: w, v => by
    have ih := real_chain nd w (exch v e)
    have st : Adj c [i,j,k] (real c i j k u v) (real c i j k u (exch v e)) :=
      ⟨leaf i j k e, by match e with | 0 | 1 | 2 => simp [leaf], real_exch nd v e⟩
    cases w <;> exact ⟨st, ih⟩

theorem trace_head (v : W) (w : List (Fin 3)) : (trace v w).head? = some v := by cases w <;> rfl
theorem trace_last : ∀ (w : List (Fin 3)) (v : W), (trace v w).getLast? = some (ends v w)
  | [], _ => rfl
  | e :: w, v => by
    have := trace_last w (exch v e)
    cases w <;> simpa [trace, ends, List.getLast?_cons_cons] using this

theorem region_real (nd : [c,i,j,k].Nodup) : ∀ (w : List (Fin 3)) (v : W),
    Region c [i,j,k] u (real c i j k u v) → Region c [i,j,k] u (real c i j k u (ends v w))
  | [], _, h => h
  | e :: w, v, h => region_real nd w _ (by
      rw [real_exch nd]
      exact region_trans h (region_sw nd _ (by match e with | 0 | 1 | 2 => simp [leaf])))

theorem region_trace (nd : [c,i,j,k].Nodup) : ∀ (w : List (Fin 3)) (v : W),
    Region c [i,j,k] u (real c i j k u v) → ∀ x, x ∈ trace v w → Region c [i,j,k] u (real c i j k u x)
  | [], _, h, x, hx => by simp [trace] at hx; exact hx ▸ h
  | e :: w, v, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact region_trace nd w _ (region_real nd [e] v h) x hx

theorem par_ends (nd : [c,i,j,k].Nodup) (par : (P → L) → Bool)
    (flip : ∀ x, Region c [i,j,k] u x → ∀ e, e ∈ [i,j,k] → par (sw c e x) = !par x) :
    ∀ (w : List (Fin 3)) (v : W), Region c [i,j,k] u (real c i j k u v) → w.length % 2 = 0 →
      par (real c i j k u (ends v w)) = par (real c i j k u v)
  | [], _, _, _ => rfl
  | [_], _, _, h => by simp at h
  | e :: f :: w, v, h, l => by
    have m : ∀ e, leaf i j k e ∈ [i,j,k] := fun e => by match e with | 0 | 1 | 2 => simp [leaf]
    have h1 := region_real nd [e] v h
    have h2 := region_real nd [e,f] v h
    have := par_ends nd par flip w _ h2 (by simp at l; omega)
    refine this.trans ?_
    change par (real c i j k u (exch (exch v e) f)) = _
    rw [real_exch nd]
    refine (flip _ h1 _ (m f)).trans ?_
    change (!par (real c i j k u (exch v e))) = _
    rw [real_exch nd, flip _ h _ (m e), Bool.not_not]

theorem four_cert (nd : [c,i,j,k].Nodup) (nu : ([c,i,j,k].map u).Nodup)
    {e : W × Nat × List (Fin 3) × List (Fin 3)} (he : e ∈ certs) :
    ∃ p g, Laced (Adj c [i,j,k]) (Region c [i,j,k] u) u (real c i j k u e.1) [e.2.1] p [g] ∧
      p.length = 24 := by
  obtain ⟨v, s, path, poly⟩ := e
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := certs_good _ he
  dsimp only at *
  have r0 : Region c [i,j,k] u (real c i j k u start) := by rw [real_start nd]; exact region_refl u
  have inj := real_inj nd nu
  -- the polygon trace returns to its start
  have back : (trace start poly).dropLast ++ [start] = trace start poly :=
    snoc_of_last (by rw [trace_last, h5])
  have ch := real_chain c i j k u nd poly start
  rw [← back, List.map_append] at ch
  have split : ∀ (p : List (P → L)) (z), Chain (Adj c [i,j,k]) (p ++ [z]) →
      Chain (Adj c [i,j,k]) p ∧ ∀ b, p.getLast? = some b → Adj c [i,j,k] b z := by
    intro p z
    induction p with
    | nil => intro _; exact ⟨trivial, by simp⟩
    | cons a t ih =>
      cases t with
      | nil => intro h; exact ⟨trivial, by intro b hb; simp at hb; exact hb ▸ h.1⟩
      | cons b t =>
        intro h
        exact ⟨⟨h.1, (ih h.2).1⟩, by simpa [List.getLast?_cons_cons] using (ih h.2).2⟩
  have sp := split _ _ ch
  refine ⟨(trace start path).map (real c i j k u), (trace start poly).dropLast.map (real c i j k u),
    ⟨?_, ?_, ?_, ?_, real_chain c i j k u nd path start, by simp [h2], by rw [← h6]; simp, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [h2]⟩
  · rw [List.head?_map, trace_head]; simp [real_start nd]
  · rw [List.getLast?_map, trace_last, h1]; rfl
  · exact nodup_map h3 fun x _ y _ => inj x y
  · intro x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact region_trace nd path start r0 w hw
    · intro hx
      obtain ⟨w, hw, rfl⟩ := real_onto nd nu x hx
      exact List.mem_map.2 ⟨w, h4 w hw, rfl⟩
  · simpa using nodup_map h7 fun x _ y _ => inj x y
  · intro g hg; rw [List.mem_singleton.1 hg]; exact sp.1
  · intro g hg a b ha hb
    rw [List.mem_singleton.1 hg] at ha hb
    have hd : (trace start poly).dropLast.head? = some start := by
      have := trace_head start poly
      cases hq : (trace start poly).dropLast with
      | nil => rw [hq] at ha; simp at ha
      | cons q t => rw [← back, hq] at this; simpa using this
    rw [List.head?_map, hd] at ha
    cases ha
    exact sp.2 b hb
  · intro g hg x hx
    rw [List.mem_singleton.1 hg] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz, e⟩ := real_onto nd nu _
      (region_trace nd poly start r0 w (List.dropLast_subset _ hw))
    exact List.mem_map.2 ⟨z, h4 z hz, e⟩
  · intro g hg a b hab
    rw [List.mem_singleton.1 hg, pairs_map] at hab
    obtain ⟨⟨x,y⟩, hx, e⟩ := List.mem_map.1 hab
    cases e
    rw [pairs_map]
    rcases h8 _ hx with r | r
    · exact .inl (List.mem_map.2 ⟨_, r, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨_, r, rfl⟩)

/-- Lemma 2 at four letters. -/
theorem four (nd : [c,i,j,k].Nodup) (nu : ([c,i,j,k].map u).Nodup) (par : (P → L) → Bool)
    (flip : ∀ x, Region c [i,j,k] u x → ∀ e, e ∈ [i,j,k] → par (sw c e x) = !par x)
    (v : P → L) (hv : Region c [i,j,k] u v) (opp : par u ≠ par v)
    (sizes : List Nat) (hs : ∀ s, s ∈ sizes → s = 6 ∨ s = 8) (cap : sizes.length ≤ 1) :
    ∃ p G, Laced (Adj c [i,j,k]) (Region c [i,j,k] u) u v sizes p G ∧ p.length = 24 := by
  obtain ⟨w, hw, rfl⟩ := real_onto nd nu v hv
  rcases classify w hw with ⟨q, _, hq, e⟩ | ⟨⟨a, ha, a1, a2⟩, ⟨b, hb, b1, b2⟩⟩
  · exfalso
    have := par_ends nd par flip q start (by rw [real_start nd]; exact region_refl u) hq
    rw [e, real_start nd] at this
    exact opp this.symm
  · match sizes, hs, cap with
    | [], _, _ =>
      obtain ⟨p, g, h, l⟩ := four_cert nd nu ha
      rw [a1] at h
      exact ⟨p, [], ⟨h.first, h.last, h.nodup, h.cover, h.chain, h.even, rfl, List.nodup_nil,
        by simp, by simp, by simp, by simp⟩, l⟩
    | [s], hs, _ =>
      rcases hs s (by simp) with rfl | rfl
      · obtain ⟨p, g, h, l⟩ := four_cert nd nu ha
        rw [a1, a2] at h; exact ⟨p, _, h, l⟩
      · obtain ⟨p, g, h, l⟩ := four_cert nd nu hb
        rw [b1, b2] at h; exact ⟨p, _, h, l⟩
    | _ :: _ :: _, _, cap => simp at cap
end four
end Lace

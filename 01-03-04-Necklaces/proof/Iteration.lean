import Pending
namespace DD
variable {V : Type} {E F G : V → V → Prop} {a b c d e f u v x y : V}
    {l m p q r t : List V} {keep : V → Bool}

/-- A cut at an unmarked end cannot itself be a marked link. -/
theorem linkSplit (h : Link x y (l++m)) (z : Route E a l b)
    (off : keep b=false) (onx : keep x=true) : Link x y l ∨ Link x y m := by
  have last : ∀ {a b : V} {w}, Route E a w b → ∃ t, w=t++[b] := by
    intro α β w s
    induction s with
    | one => exact ⟨[],rfl⟩
    | join _ _ _ _ ih => obtain ⟨v,rfl⟩ := ih;exact ⟨_,by rw [←List.append_assoc]⟩
  rcases splitLink h with A|A|⟨⟨s,B⟩,_⟩
  · exact Or.inl A
  · exact Or.inr A
  obtain ⟨j,J⟩ := last z
  have Q := congrArg List.reverse (B.symm.trans J)
  simp at Q
  rw [Q.1,off] at onx
  contradiction

theorem silentPart (cp : p.filter keep=[]) (h : Link x y p) (onx : keep x=true) : False := by
  obtain ⟨j,k,rfl⟩ := h
  simp [onx] at cp

/-- The last piece of the ladder may contain future cut endpoints.
Every earlier piece is internal to an auxiliary interval. -/
inductive Guarded (E : V → V → Prop) (keep : V → Bool) : V → List V → V → Prop where
| base {l m x u v w} : Route E x l u → E x v → Route E v m w →
    l.filter keep=[] → keep u=false → keep w=false → Guarded E keep u (l++m) w
| wrap {l m p u b c d e f} : Ladder E u m b → Route E c l d → Route E e p f →
    E b c → E d e → (l++m).filter keep=[] → keep f=false →
    Guarded E keep u (l++m++p) f

theorem Guarded.move (s : ∀ x y, E x y → E y x) (h : Guarded E keep a l b) :
    ∃ m, m.Perm l ∧ Route E a m b ∧ Preserves keep l m ∧
    keep b=false ∧ (∃ t, l=t++[b]) := by
  have last : ∀ {a b : V} {w}, Route E a w b → ∃ t, w=t++[b] := by
    intro α β w z
    induction z with
    | one => exact ⟨[],rfl⟩
    | join _ _ _ _ ih => obtain ⟨v,rfl⟩ := ih;exact ⟨_,by rw [←List.append_assoc]⟩
  cases h with
  | @base r t x u v w A B C D U W =>
    obtain ⟨k,K⟩ := last C
    refine ⟨_,(List.reverse_perm r).append_right t,(A.rev s).join B C,⟨?_,?_⟩,W,
      ⟨r++k,by rw [K,List.append_assoc]⟩⟩
    · simp [List.filter_reverse,D]
    intro j k a b h
    rcases linkSplit h A U a with g|g
    · exact False.elim (silentPart D g a)
    exact g.right _
  | @wrap r t p u g c d e f A B C D H I J =>
    obtain ⟨k,K⟩ := last C
    obtain ⟨v,perm,R⟩ := A.reorder s
    refine ⟨_,((perm.append_right r).trans List.perm_append_comm).append_right p,
      (R.join D B).join H C,⟨?_,?_⟩,J,⟨r++t++k,by simp [K]⟩⟩
    · have G := ((perm.append_right r).trans List.perm_append_comm).filter keep
      rw [I] at G
      rw [List.filter_append (r++t) p,List.filter_append (v++r) p,I,List.perm_nil.mp G]
    intro j z a b h
    rcases splitLink h with L|L|⟨⟨w,F⟩,_⟩
    · exact False.elim (silentPart I L a)
    · exact L.right _
    rw [F] at I
    simp [a] at I

/-- Local input before a repair. E permits only genuine links and the
exceptions scheduled strictly later. There is no assumed output path. -/
inductive Pieces (E : V → V → Prop) (keep : V → Bool) : V → List V → V → Prop where
| three {l m p q a u v b c d e f} :
    Route E a l u → Route E v m b → Route E c p d → Route E e q f →
    E u d → E c v → E b e → keep u=false → keep b=false → keep d=false →
    p.filter keep=[] → Pieces E keep a (l++m++p++q) f
| large {l m p q a b c d e f u v} :
    Route E a l b → Guarded E keep c m d → Route E e p f → Route E u q v →
    E b e → E f c → E d u → keep b=false → keep f=false →
    p.filter keep=[] → Pieces E keep a (l++m++p++q) v

theorem perform (s : ∀ x y, E x y → E y x) (h : Pieces E keep a l b) :
    ∃ m, m.Perm l ∧ Route E a m b ∧ Preserves keep l m := by
  cases h with
  | @three l m p q a u v b c d e f A B C D H I J U V W clearP =>
    obtain ⟨r,perm⟩ := repairThree s A B C D H I J
    refine ⟨_,perm,r,⟨by simp [List.filter_reverse,clearP],?_⟩⟩
    intro x y X Y L
    rw [List.append_assoc,List.append_assoc] at L
    rcases linkSplit L A U X with t|t
    · exact (((t.left _).left _).left _)
    rcases linkSplit t B V X with g|g
    · exact (g.right _).left _
    rcases linkSplit g C W X with k|k
    · exact False.elim (silentPart clearP k X)
    exact k.right _
  | @large l m p q a b c d e f u v A B C D H I J U W clearP =>
    obtain ⟨k,perm,R,T,V,⟨z,Z⟩⟩ := B.move s
    refine ⟨l++p++k++q,?_,((A.join H C).join I R).join J D,⟨?_,?_⟩⟩
    · apply List.Perm.append_right
      rw [List.append_assoc,List.append_assoc]
      exact List.Perm.append_left _ ((perm.append_left p).trans List.perm_append_comm)
    · simp [clearP,T.1]
    intro x y X Y L
    rw [List.append_assoc,List.append_assoc] at L
    rcases linkSplit L A U X with t|t
    · exact (((t.left _).left _).left _)
    rcases splitLink t with g|g|⟨⟨w,F⟩,_⟩
    · exact ((T.2 x y X Y g).right _).left _
    · rcases linkSplit g C W X with j|j
      · exact False.elim (silentPart clearP j X)
      exact j.right _
    have G := congrArg List.reverse (F.symm.trans Z)
    simp at G
    rw [G.1,V] at X
    contradiction

/-- The inputs for each step refer to the original order. Only the set of
pending endpoints and the permitted edge relation change between steps. -/
inductive Plan (original : List V) (a b : V) (goal : V → V → Prop) :
    (V → Bool) → (V → V → Prop) → Prop where
| done {keep} : Plan original a b goal keep goal
| step {current next E F} :
    (∀ x, next x=true → current x=true) → (∀ x y, F x y → F y x) →
    (∀ m, m.Perm original → Preserves current original m →
      Route E a m b → Pieces F next a m b) →
    Plan original a b goal next F → Plan original a b goal current E

theorem Plan.execute (h : Plan l a b G keep E) (p : m.Perm l)
    (i : Preserves keep l m) (z : Route E a m b) :
    ∃ r, r.Perm l ∧ Route G a r b := by
  induction h generalizing m with
  | done => exact ⟨m,p,z⟩
  | step sub s inputs _ ih =>
    obtain ⟨r,t,g,u⟩ := perform s (inputs m p i z)
    exact ih (t.trans p) ((i.restrict sub).chain u) g

theorem P17_from_plan {n : Nat} {hn : 0<n} {l : List (Word n)}
    {a b : Word n} {keep : Word n → Bool} {E : Word n → Word n → Prop}
    (span : Spans hn 0 l) (initial : Route E a l b)
    (h : Plan l a b (OrbAdj hn) keep E) : ∃ r, Code hn r := by
  obtain ⟨_,p,t⟩ := h.execute (List.Perm.refl _) ⟨rfl,fun _ _ _ _ g => g⟩ initial
  exact P17_from_repair span p t
end DD

import Bypass
open DD Flux Merge Reserve
namespace Universal
variable {V : Type} {A B : List V} {F T X : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b c d : V}

/-- A single internal shortcut closes the other two ends after two cuts in q.
The other component of the shortcut may be a doubled edge. -/
theorem cutTwo (opt : Extremal A B G F q) (pf : F.Perm (((a,d)::(c,b)::X)++T))
    (qa : q a) (qc : q c) (ext : ∀ e∈X,¬q e.1)
    (sp : Sparse q F ((a,d)::(c,b)::X)) (chord : G c d) :
    Opening A B G F q ((c,d)::T) X a b := by
  let W := (c,d)::T
  have cq : Closed q (((a,d)::(c,b)::X)++T) := fun e m => opt.2.1 _ (pf.symm.subset m)
  have me : (a,d)∈F := pf.symm.subset List.mem_cons_self
  have qd : q d := (opt.2.1 _ me).mp qa
  have qb : q b := (cq _ (List.mem_cons_of_mem _ List.mem_cons_self)).mp qc
  have de : Twice A B (((a,b)::X)++W) := by
    have k : (((a,b)::X)++W).Perm ((a,b)::(c,d)::(X++T)) :=
      (List.perm_middle (l₁:=X) (l₂:=T) (a:=(c,d))).cons (a,b)
    have i := (pf.symm.map Prod.fst).trans opt.1.1.1.1
    have j := (pf.symm.map Prod.snd).trans opt.1.1.1.2
    exact ⟨(k.map Prod.fst).trans i,(k.map Prod.snd).trans ((List.Perm.swap _ _ _).trans j)⟩
  have closed : Closed q (((a,b)::X)++W) := by
    intro e m
    rcases List.mem_cons.mp m with rfl|k
    · exact iff_of_true qa qb
    rcases List.mem_append.mp k with i|i
    · exact cq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl i))))
    rcases List.mem_cons.mp i with rfl|j
    · exact iff_of_true qc qd
    exact cq _ (List.mem_append.mpr (.inr j))
  have ab : Tied W (a,b) := fun p cl => separatedTie de cl q closed qa ext
  have cd : Tied W (c,d) := tiedMem List.mem_cons_self
  refine ⟨qa,qb,de,?_,?_,?_,?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|k
    · exact chord
    exact opt.1.1.2 _ (pf.symm.subset (List.mem_append.mpr (.inr k)))
  · intro e m
    have j : e∈F := pf.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inl m))))
    exact ⟨ext e m,fun v => ext e m ((opt.2.1 _ j).mpr v),opt.1.1.2 e j⟩
  · exact preserves (Y:=[(c,d)]) opt pf sp
  let p := fun z => Tied W (a,z) ∨ Tied W (c,z)
  have cl : Closed (fun z => q z ∧ p z) F := by
    intro e m
    have k := opt.2.1 _ m
    rcases List.mem_cons.mp (pf.subset m) with rfl|i
    · exact and_congr k (iff_of_true (.inl (tieSelf a W)) (.inr cd))
    rcases List.mem_cons.mp i with rfl|j
    · exact and_congr k (iff_of_true (.inr (tieSelf c W)) (.inl ab))
    rcases List.mem_append.mp j with z|z
    · simp [←k,ext e z]
    have w : Tied W e := tiedMem (List.mem_cons_of_mem _ z)
    have f (t) : Tied W (t,e.1) ↔ Tied W (t,e.2) :=
      ⟨fun u => transTie u w,fun u => transTie u (revTie w)⟩
    exact and_congr k (or_congr (f a) (f c))
  have piece (u) (mu : u∈A++B) (qu : q u) (nu : ¬Tied W (a,u)) : Tied W (c,u) :=
    (((indivisible opt (opt.1.1.ends me).1 mu qa qu _ cl).mp
      ⟨qa,.inl (tieSelf a W)⟩).2).resolve_left nu
  intro u mu v mv qu qv nu nv
  exact transTie (revTie (piece u mu qu nu)) (piece v mv qv nv)
end Universal
#print axioms Universal.cutTwo

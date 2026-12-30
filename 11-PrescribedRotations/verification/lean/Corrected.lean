import Odd
namespace DD.Blocks
variable {n : Nat} {hn : 0<n} {l m : List (Word n)} {a b : Word n}

theorem finishSafe {q : List (Job n)} (O : Ordered hn l)
    (s : Sorted q) (u : Unique q) (p : m.Perm l) (i : Preserves (keep q) l m)
    (r : Route (Allow hn q) a m b) :
    ∃ t, t.Perm l ∧ Route (OrbAdj hn) a t b ∧ Preserves (keep (n:=n) []) l t := by
  induction q generalizing m with
  | nil =>
    have e : Allow hn []=OrbAdj hn := by funext a b;simp [Allow]
    rw [e] at r
    exact ⟨m,p,r,i⟩
  | cons J q ih =>
    obtain ⟨t,P,R,I⟩ := perform (symmetry hn q) (localStep hn J q s u l a b m O p i r)
    exact ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2 (P.trans p)
      ((i.restrict (fun _ h => more h)).chain I) R

theorem safeMem {x : W} (g : Safe n x) (o : Ordered hn l) : tag n x ∈ l := by
  apply (o.1 _).mpr
  rw [tagStream _ g.2.1]
  cases n with
  | zero => omega
  | succ k => exact g.1.bottom g.2.1 g.2.2.1

theorem protectedOrbitRoute (hn : 0<n) (odd : n%2=1) :
    ∃ (t : List (Word n)), ∃ a b, Spans hn 0 t ∧ Route (OrbAdj hn) a t b ∧
      (∀ z, z ∈ t ↔ Small (stream hn z)) ∧
      (∀ x y, Safe n x → Safe n y → y ≺ x →
        ∃ i j, i < j ∧ At t i (tag n x) ∧ At t j (tag n y)) ∧
      (∀ x y, Safe n x → Safe n y → OriginalNext n x y →
        Link (tag n x) (tag n y) t) := by
  obtain ⟨l,a,b,O,S,R⟩ := jobRoute hn odd
  obtain ⟨q,u,s,c⟩ := queue O
  rw [covered hn c] at R
  obtain ⟨t,p,r,h⟩ := finishSafe O s u (List.Perm.refl _) ⟨rfl,fun _ _ _ _ g => g⟩ R
  have onK : ∀ x, Safe n x → keep [] (tag n x)=true :=
    fun x g => retained.mpr ⟨x,Or.inr g,rfl⟩
  have pm := p.map (rep hn)
  refine ⟨t,a,b,⟨pm.nodup_iff.mpr S.1,fun z m => S.2.1 z (p.mem_iff.mp m),
    fun z v => pm.mem_iff.mpr (S.2.2 z v)⟩,r,fun z => p.mem_iff.trans (O.1 z),?_,?_⟩
  · intro x y X Y lt
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (p.mem_iff.mpr (safeMem X O))
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp (p.mem_iff.mpr (safeMem Y O))
    have A : At t i (tag n x) := ⟨hi,e⟩
    have B : At t j (tag n y) := ⟨hj,f⟩
    refine ⟨i,j,?_,A,B⟩
    have d := tagRank hn X.2.1 Y.2.1 (X.1.head X.2.2.1) (Y.1.head Y.2.2.1) lt
    apply Nat.lt_of_not_ge
    intro bad
    rcases Nat.eq_or_lt_of_le bad with eq|rev
    · subst j
      rw [A.uniq B] at d
      exact Nat.lt_irrefl _ d
    have F := O.2.filter (keep [])
    rw [h.1] at F
    exact Nat.lt_asymm d (markedPair (R:=fun a b => rank hn a < rank hn b)
      F B A (onK y Y) (onK x X) rev)
  · exact fun x y X Y step => survives O step Y.2.2.1 h (onK x X) (onK y Y)
#print axioms protectedOrbitRoute
end DD.Blocks

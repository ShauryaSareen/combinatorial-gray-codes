import Islands
open DD Flux Merge
namespace Universal
open Classical
variable {V : Type} {A B : List V} {F R T X Y : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop}

theorem islandEdge (opt : Extremal A B G F q) (t : Cover A B G (Y++R))
    (pf : F.Perm (X++R))
    (fst : (X.map Prod.fst).Perm (Y.map Prod.fst))
    (snd : (X.map Prod.snd).Perm (Y.map Prod.snd))
    {a b u : V} (ma : a∈A++B) (qa : q a) (sb : Shore (A++B) q b)
    (ab : Tied (Y++R) (a,b)) (hu : Isolated (A++B) q (Y++R) u) :
    ∃ e∈Y, q e.1 ∧ q e.2 ∧ Tied (Y++R) (u,e.1) := by
  let p := fun z => Tied (Y++R) (u,z)
  have cl : Closed p (Y++R) := by
    intro e m
    exact ⟨fun d => transTie d (tiedMem m),fun d => transTie d (revTie (tiedMem m))⟩
  have inner (z) (mz : z∈A++B) (v : p z) : q z :=
    Classical.byContradiction fun bad => hu.2 _ ⟨mz,bad⟩ v
  apply Classical.byContradiction;intro bad
  have avoid (e) (m : e∈Y) : ¬p e.1 ∧ ¬p e.2 := by
    have j : e∈Y++R := List.mem_append.mpr (.inl m)
    have ends := t.ends j
    have k := cl e j
    have z : ¬p e.1 := fun v => bad ⟨e,m,inner _ ends.1 v,inner _ ends.2 (k.mp v),v⟩
    exact ⟨z,fun v => z (k.mpr v)⟩
  have old : Closed p F := by
    intro e m
    rcases List.mem_append.mp (pf.subset m) with j|j
    · obtain ⟨d,md,ed⟩ := List.mem_map.mp (fst.subset (List.mem_map_of_mem j))
      obtain ⟨f,mf,ef⟩ := List.mem_map.mp (snd.subset (List.mem_map_of_mem j))
      rw [←ed,←ef]
      exact iff_of_false (avoid d md).1 (avoid f mf).2
    exact cl _ (List.mem_append.mpr (.inr j))
  have ua := indivisible opt hu.1 ma (inner _ hu.1 (tieSelf _ _)) qa
  exact hu.2 _ sb (transTie ((ua _ old).mp (tieSelf u _)) ab)

/-- Exterior deletions in distinct components, with no limit on the cuts in q. -/
def Sparse (q : V → Prop) (F X : List (Arc V)) :=
  ∀ e∈X, ¬q e.1 → ∃ W, X.Perm (e::W) ∧ ∀ f∈W, ¬Tied F (e.1,f.1)

theorem preserves (opt : Extremal A B G F q) (pf : F.Perm (X++R))
    (sp : Sparse q F X) : Preserves (Shore (A++B) q) F (Y++R) := by
  have out (e) (m : e∈F) (h : ¬q e.1) : Tied R e := by
    rcases List.mem_append.mp (pf.subset m) with j|j
    · obtain ⟨W,p,v⟩ := sp _ j h
      obtain ⟨a,b⟩ := e
      have k : F.Perm ((a,b)::W++R) := pf.trans (p.append_right _)
      have bal : Twice A B ((a,b)::W++R) :=
        ⟨(k.symm.map _).trans opt.1.1.1.1,(k.symm.map _).trans opt.1.1.1.2⟩
      intro l cl
      apply separatedTie bal cl (fun x => Tied F (a,x)) _ (tieSelf a F) v
      intro f z
      have d := tiedMem (k.symm.subset z)
      exact ⟨fun w => transTie w d,fun w => transTie w (revTie d)⟩
    exact tiedMem j
  intro a b sa sb c p cl
  have u : Closed (fun z => ¬q z ∧ p z) F := by
    intro e m
    have w := opt.2.1 _ m
    by_cases h : q e.1
    · simp [h,w.mp h]
    exact and_congr (not_congr w) (out e m h p (fun f j => cl f (List.mem_append.mpr (.inr j))))
  simpa [sa.2,sb.2] using c _ u

theorem obstruction (opt : Extremal A B G F q) (pf : F.Perm (X++R))
    (sp : Sparse q F X)
    (fst : (X.map Prod.fst).Perm (Y.map Prod.fst))
    (snd : (X.map Prod.snd).Perm (Y.map Prod.snd))
    (legal : ∀ e∈Y,G e.1 e.2)
    (cross : ∃ e∈Y, ¬(q e.1 ↔ q e.2)) :
    ∃ e∈Y,∃ f∈Y, q e.1 ∧ q e.2 ∧ q f.1 ∧ q f.2 ∧ ¬Tied (Y++R) (e.1,f.1) := by
  have t : Cover A B G (Y++R) := by
    have l := (pf.symm.map Prod.fst).trans opt.1.1.1.1
    have u := (pf.symm.map Prod.snd).trans opt.1.1.1.2
    rw [List.map_append] at l u
    refine ⟨⟨by rw [List.map_append];exact (fst.symm.append_right _).trans l,
      by rw [List.map_append];exact (snd.symm.append_right _).trans u⟩,?_⟩
    intro e j
    rcases List.mem_append.mp j with m|m
    · exact legal _ m
    exact opt.1.1.2 _ (pf.symm.subset (List.mem_append.mpr (.inr m)))
  have c : ∃ x∈A++B, q x ∧ ∃ y,Shore (A++B) q y ∧ Tied (Y++R) (x,y) := by
    obtain ⟨e,m,h⟩ := cross
    have j : e∈Y++R := List.mem_append.mpr (.inl m)
    obtain ⟨i,k⟩ := t.ends j
    by_cases a : q e.1
    · exact ⟨_,i,a,_,⟨k,fun b => h (iff_of_true a b)⟩,tiedMem j⟩
    have b : q e.2 := Classical.byContradiction fun b => h (iff_of_false a b)
    exact ⟨_,k,b,_,⟨i,a⟩,revTie (tiedMem j)⟩
  obtain ⟨u,v,hu,hv,d⟩ := twoIslands opt t (preserves opt pf sp) c
  obtain ⟨a,ma,qa,b,sb,ab⟩ := c
  obtain ⟨e,m,s,g,w⟩ := islandEdge opt t pf fst snd ma qa sb ab hu
  obtain ⟨f,l,h,i,z⟩ := islandEdge opt t pf fst snd ma qa sb ab hv
  exact ⟨e,m,f,l,s,g,h,i,fun t => d (transTie w (transTie t (revTie z)))⟩
end Universal
#print axioms Universal.obstruction

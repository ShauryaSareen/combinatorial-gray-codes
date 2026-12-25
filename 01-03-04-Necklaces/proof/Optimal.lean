import Local
import Degree
open DD Flux BandFlow
namespace Merge
variable {V : Type} {A B : List V} {F R : List (Arc V)} {G : V → V → Prop}

theorem squareBlocked {a b c d : V} (best : Best A B G F)
    (pf : F.Perm ([(a,b),(c,d)]++R)) (ad : G a d) (cb : G c b) : Tied F (a,c) := by
  classical
  intro q cq
  apply Classical.byContradiction;intro ne
  have qa : q a ↔ q b := cq (a,b) (pf.symm.subset (by simp))
  have qc : q c ↔ q d := cq (c,d) (pf.symm.subset (by simp))
  have ap : ¬Tied F (a,d) := fun k => ne ((k _ cq).trans qc.symm)
  have cp : ¬Tied F (c,b) := fun k => ne (qa.trans (k _ cq).symm)
  have m : R ⊆ F := fun _ j => pf.symm.subset (List.mem_append.mpr (.inr j))
  have z : (a,d)∉R := fun j => ap (tiedMem (m j))
  have w : (c,b)∉R := fun j => cp (tiedMem (m j))
  have ac : a≠c := by intro e;apply ne;exact iff_of_eq (congrArg q e)
  have nd := (List.nodup_append.mp (pf.nodup_iff.mp best.1.1)).2.1
  have g : Factor A B G ([(a,d),(c,b)]++R) := by
    refine rotateFactor pf best.1 (.refl _) (List.Perm.swap _ _ _) ?_ ?_
    · simp [ac,z,w,nd]
    intro e t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;> assumption
  have sep : Separate F [(a,b),(c,d)] := by
    intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · refine ⟨fun x => q a ↔ q x,fun j u => by simp [cq _ u],Iff.rfl,?_⟩
      intro j m k;rcases List.mem_cons.mp m with rfl|m
      · contradiction
      rw [List.mem_singleton.mp m];exact ne
    refine ⟨fun x => q c ↔ q x,fun j u => by simp [cq _ u],Iff.rfl,?_⟩
    intro j m k;rcases List.mem_cons.mp m with rfl|m
    · exact fun t => ne t.symm
    exact (k (List.mem_singleton.mp m)).elim
  have t := budget (X:=[]) best (by simpa using pf) sep g
  exact Nat.not_le_of_lt (addStrict (Y:=[(a,d),(c,b)]) List.mem_cons_self ap) t

theorem minSize {S : List V} {E : V → V → Prop} (reg : Regular S E)
    {v : V} (m : v∈S) : 3≤S.length := by
  obtain ⟨a,b,e,h⟩ := reg.2 v m
  have x := reg.1 _ _ ((h a).mpr (.inl rfl))
  have y := reg.1 _ _ ((h b).mpr (.inr rfl))
  exact sizeBound (l:=[v,a,b]) (by simp [e,x.2.2.1,y.2.2.1])
    (by intro j t;simp only [List.mem_cons,List.not_mem_nil,or_false] at t
        rcases t with rfl|rfl|rfl <;> first | exact m | exact x.2.1 | exact y.2.1)

variable {n r : Nat} {hn : 0<n}
theorem optimalObstruction (hr : 2*r<n) (cov : Covered hn r) (no : ¬BandCycle hn r) :
    ∃ A B F, Spans hn r (A++B) ∧ Best A B (OrbAdj hn) F ∧ ¬Joined (A++B) F := by
  obtain ⟨x,y,u,v,e⟩ := firstEdge hn hr
  obtain ⟨A,B,T,s,f,_⟩ := cov _ _ u v e
  obtain ⟨W,b⟩ := bestExists f
  refine ⟨A,B,W,s,b,?_⟩
  intro j
  have g := regular b.1.1 (nodup_map s.1) b.1.2.1 b.1.2.2.1
  obtain ⟨a,m,_⟩ := List.mem_map.mp (s.2.2 _ u)
  apply no
  apply band_of_connected s (minSize g m) g j.connected
  intro a d z
  rcases z with h|h
  · exact b.1.2.2.2 _ h
  exact OrbAdj.symm _ _ (b.1.2.2.2 _ h)

theorem freeObstruction (lo : 7≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (free : ∀ a, band r a → Free hn a) (no : ¬BandCycle hn r) :
    ∃ A B F, Spans hn r (A++B) ∧ Best A B (OrbAdj hn) F ∧ ¬Joined (A++B) F :=
  optimalObstruction hr (freeCovered lo odd lr hr free) no
end Merge

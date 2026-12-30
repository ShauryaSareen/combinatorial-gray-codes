import Exchange
open DD Flux Merge Reserve BandFlow
namespace Universal
variable {V : Type} {A B : List V} {F R T X Y : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop}
theorem decodeDisjoint {A B : List V} {F : List (Arc V)} (dis : ∀ a∈A, ∀ b∈B, a≠b)
    (bp : ∀ e ∈ F, e.1∈A ∧ e.2∈B) (dem : ∀ p, net p F=diff A B p) :
    (F.map Prod.fst).Perm A ∧ (F.map Prod.snd).Perm B := by
  classical
  have h (v : V) : (F.map Prod.fst).count v=A.count v ∧
      (F.map Prod.snd).count v=B.count v := by
    let p : Cut V := fun u => decide (u=v)
    have k := (netDef p F).2.symm.trans (dem p)
    have eq : val p=fun u => if u=v then 1 else 0 := by funext; simp [p,val]
    simp only [diff,eq,delta] at k
    by_cases a : v∈A
    · have b : v∉B := fun m => dis _ a _ m rfl
      have f : v ∉ F.map Prod.snd := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact b (bp _ m).2
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp b
      omega
    · have f : v ∉ F.map Prod.fst := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact a (bp _ m).1
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp a
      omega
  exact ⟨List.perm_iff_count.mpr fun v => (h v).1,List.perm_iff_count.mpr fun v => (h v).2⟩

/-- Repeated endpoints are counted with their multiplicities in the lists.
A cut is closed if all allowed arcs out of its left side land on its right side. -/
def Sealed (A B : List V) (P : V → V → Prop) (p : Cut V) :=
  ∀ x∈A,∀ y∈B,P x y → p x → p y

def Fits (A B : List V) (P : V → V → Prop) :=
  ∀ p,Sealed A B P p → diff A B p ≤ 0

theorem hall (dis : ∀ a∈A,∀ b∈B,a≠b) (same : A.length=B.length)
    (fit : Fits A B G) : ∃ Y,Ladder.Matches A B G Y := by
  classical
  let U := (A.flatMap fun a => B.map fun b => (a,b)).filter fun e => decide (G e.1 e.2)
  have em (a b) : (a,b)∈U ↔ a∈A ∧ b∈B ∧ G a b := by simp [U,and_assoc]
  let E := (List.replicate A.length U).flatten
  have md : Modular (diff A B) := by
    have z := balanceMod same
    exact ⟨fun p q => by have := z.1 p q;simp only at this;omega,
      fun p => by have := z.2 p;simp only at this;omega⟩
  have ok (p) : diff A B p ≤ cap p E := by
    by_cases k : Sealed A B G p
    · exact Int.le_trans (fit p k) (capBound p E).1
    unfold Sealed at k
    have fails : ∃ a∈A,∃ b∈B,G a b ∧ p a ∧ ¬p b := by
      apply Classical.byContradiction;intro no
      exact k fun a m b j g t => Classical.byContradiction fun z => no ⟨a,m,b,j,g,t,z⟩
    obtain ⟨a,m,b,j,g,pa,pb⟩ := fails
    have cr : (a,b)∈Ladder.crossings p U :=
      List.mem_filter.mpr ⟨(em a b).mpr ⟨m,j,g⟩,by simp [pa,pb]⟩
    have u : 1≤cap p U := by
      rw [Ladder.capLen];have := List.length_pos_of_mem cr;omega
    have large (k : Nat) : (k:Int)≤cap p (List.replicate k U).flatten := by
      induction k with
      | zero => simp [cap]
      | succ k ih => rw [List.replicate_succ,List.flatten_cons,capApp];omega
    rw [diff,Ladder.sumLen,Ladder.sumLen]
    have := List.length_filter_le p A
    have h : (A.length:Int) ≤ cap p E := large _
    omega
  obtain ⟨Y,l,h⟩ := chooseArcs md ok
  have ends (e) (m : e∈Y) : e.1∈A ∧ e.2∈B ∧ G e.1 e.2 := by
    obtain ⟨L,mL,me⟩ := List.mem_flatten.mp (l.subset m)
    have eq : L=U := (List.mem_replicate.mp mL).2
    exact (em _ _).mp (eq ▸ me)
  obtain ⟨d,e⟩ := decodeDisjoint dis (fun a m => ⟨(ends a m).1,(ends a m).2.1⟩) h
  exact ⟨Y,d,e,fun a m => (ends _ m).2.2⟩

/-- Only data on the deleted ends and the retained paths are used.
An internal allowed replacement in the small component must start in
one fixed connected piece of the retained graph. -/
structure Attempt (G : V → V → Prop) (F : List (Arc V)) (q : V → Prop)
    (X R : List (Arc V)) (P : V → V → Prop) : Prop where
  cuts : F.Perm (X++R)
  sparse : Sparse q F X
  legal : ∀ a b,P a b → G a b
  exits : ∃ x∈X.map Prod.fst,∀ y,P x y → ¬(q x ↔ q y)
  inside : ∀ a b c d, P a b → P c d → q a → q b → q c → q d → Tied R (a,c)

theorem defect (nd : (A++B).Nodup) (opt : Extremal A B G F q)
    {P : V → V → Prop} (att : Attempt G F q X R P) :
    ∃ p,Sealed (X.map Prod.fst) (X.map Prod.snd) P p ∧
      0<diff (X.map Prod.fst) (X.map Prod.snd) p := by
  have dis : ∀ a∈X.map Prod.fst,∀ b∈X.map Prod.snd,a≠b := by
    intro a ma b mb
    have sub : X ⊆ F := fun _ m => att.cuts.symm.subset (List.mem_append.mpr (.inl m))
    have l := opt.1.1.1.1.subset (List.map_subset (f:=Prod.fst) sub ma)
    have u := opt.1.1.1.2.subset (List.map_subset (f:=Prod.snd) sub mb)
    exact (List.nodup_append.mp nd).2.2 _ (by simpa using l) _ (by simpa using u)
  apply Classical.byContradiction;intro bad
  obtain ⟨Y,l,u,g⟩ := hall (G:=P) dis (by simp)
    (fun p h => Int.le_of_not_gt fun v => bad ⟨_,h,v⟩)
  obtain ⟨x,m,h⟩ := att.exits
  obtain ⟨e,j,s⟩ := List.mem_map.mp (l.symm.subset m)
  have ex : ¬(q e.1 ↔ q e.2) := s.symm ▸ h e.2 (s ▸ g e j)
  obtain ⟨a,ma,b,mb,qa,qb,qc,qd,z⟩ := obstruction opt att.cuts att.sparse l.symm u.symm
    (fun f t => att.legal _ _ (g f t)) ⟨e,j,ex⟩
  exact z (tiedMono (att.inside _ _ _ _ (g a ma) (g b mb) qa qb qc qd)
    (List.subset_append_right _ _))
end Universal
#print axioms Universal.defect

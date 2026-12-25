import Compress
open Flux DD BandFlow Classical
namespace Merge
variable {V : Type} {A B : List V} {F R X Y : List (Arc V)} {G : V → V → Prop}
    {q : V → Prop}

noncomputable def mass (L : List V) (q : V → Prop) :=
  (L.filter (fun x => decide (q x))).length

theorem lessMass {L : List V} {p : V → Prop} {v : V}
    (sub : ∀ x,p x → q x) (m : v∈L) (yes : q v) (no : ¬ p v) :
    mass L p < mass L q := by
  have aux (W : List V) : mass W p ≤ mass W q := by
    induction W with
    | nil => exact Nat.le_refl _
    | cons a W ih =>
      have h := sub a
      by_cases i : p a <;> by_cases j : q a <;> simp [mass,i,j] at * <;> omega
  induction L with
  | nil => cases m
  | cons a L ih =>
    rcases List.mem_cons.mp m with rfl|m
    · have := aux L
      simp [mass,yes,no] at *;omega
    have h := sub a
    have t := ih m
    by_cases i : p a <;> by_cases j : q a <;> simp [mass,i,j] at * <;> omega

def NonemptyOn (L : List V) (q : V → Prop) := ∃ v∈L,q v
def Shortest (A B : List V) (G : V → V → Prop) (F : List (Arc V)) (q : V → Prop) :=
  Best A B G F ∧ Closed q F ∧ NonemptyOn (A++B) q ∧
  ∀ T p, Best A B G T → Closed p T → NonemptyOn (A++B) p →
    mass (A++B) q ≤ mass (A++B) p

theorem chooseShortest (b : Best A B G F) (c : Closed q F) (ne : NonemptyOn (A++B) q) :
    ∃ T p, Shortest A B G T p := by
  induction ht : mass (A++B) q using Nat.strongRecOn generalizing q F with
  | ind k ih =>
    by_cases h : ∃ T p, Best A B G T ∧ Closed p T ∧
        NonemptyOn (A++B) p ∧ mass (A++B) p<k
    · obtain ⟨T,p,z,y,x,w⟩ := h
      exact ih _ w z y x rfl
    refine ⟨_,_,b,c,ne,?_⟩
    intro T p z y x
    rw [ht];exact Nat.le_of_not_gt (fun l => h ⟨_,_,z,y,x,l⟩)

theorem endpoints {e : Arc V} (f : Factor A B G F) (m : e∈F) :
    e.1 ∈ A++B ∧ e.2∈A++B := by
  have a := f.2.1.subset (List.mem_map_of_mem m)
  have b := f.2.2.1.subset (List.mem_map_of_mem m)
  simp only [List.mem_append,or_self] at a b
  exact ⟨List.mem_append.mpr (.inl a),List.mem_append.mpr (.inr b)⟩

theorem tightBest {Z : List (Arc V)} (best : Best A B G F) (perm : F.Perm (Z++X++R))
    (sep : Separate F Z) (next : Factor A B G (Y++R))
    (tight : rk F + X.length ≤ rk (Y++F)) : Best A B G (Y++R) := by
  have q := best.1
  have b : Twice A B (Z++(X++R)) := by
    rw [←List.append_assoc]
    exact ⟨(perm.symm.map _).trans q.2.1,(perm.symm.map _).trans q.2.2.1⟩
  rw [List.append_assoc] at perm
  have nd : Z.Nodup := (List.nodup_append.mp (perm.nodup_iff.mp q.1)).1
  have t : Separate (Z++(X++R)) Z := by
    intro e m
    obtain ⟨p,u,v,w⟩ := sep e m
    exact ⟨p,fun a g => u a (perm.symm.subset g),v,w⟩
  have v := retain nd b t
  have z := gain Y (List.subset_append_right (Z++X) R)
  rw [List.append_assoc] at z
  have d := rk_perm perm
  have := rankCost X R
  rw [rk_perm (perm.append_left Y)] at tight
  refine ⟨next,?_⟩
  intro T h
  have := best.2 T h
  omega

theorem noDoubleCut {a b c d u v : V}
    (s : Shortest A B G F q)
    (pf : F.Perm ([(a,b),(c,d),(u,v)]++R))
    (qa : ¬q a) (qc : q c) (qu : q u)
    (nd : ([(a,d),(c,v),(u,b)]++R).Nodup)
    (ad : G a d) (cv : G c v) (ub : G u b) : False := by
  let Y : List (Arc V) := [(a,d),(c,v),(u,b)]
  have best := s.1
  have cq := s.2.1
  have next : Factor A B G (Y++R) := by
    refine rotateFactor pf best.1 (.refl _) ?_ nd ?_
    · exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _) |>.symm
    · intro e m
      simp only [Y,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> assumption
  have cd : (c,d)∈F := pf.symm.subset (by simp)
  have qd : q d := (cq _ cd).mp qc
  have apart : ¬Tied F (a,d) := fun h => qa ((h _ cq).mpr qd)
  have sep : Separate F [(a,b),(c,d)] := by
    intro e m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · refine ⟨fun x => ¬q x,fun j u => not_congr (cq j u),qa,?_⟩
      intro f m e
      rw [List.mem_singleton.mp ((List.mem_cons.mp m).resolve_left e)]
      exact fun t => t qc
    refine ⟨q,cq,qc,?_⟩
    intro f m e
    rw [(List.mem_cons.mp m).resolve_right (fun t => e (List.mem_singleton.mp t))]
    exact qa
  have opt := tightBest (X:=[(u,v)]) best pf sep next
    (addStrict (Y:=Y) List.mem_cons_self apart)
  obtain ⟨p,cl,e,m,bad⟩ := obstruction best pf next List.mem_cons_self apart
  have j : (p a ↔ p d) ∧ (p c ↔ p v) ∧ (p u ↔ p b) ∧ Closed p R := by
    simpa only [Y,List.cons_append,List.nil_append,closedCons] using cl
  have pr := j.2.2.2
  have k : Twice A B ([(a,b),(c,d),(u,v)]++R) :=
    ⟨(pf.symm.map _).trans best.1.2.1,(pf.symm.map _).trans best.1.2.2.1⟩
  have eq := separatedTie (X:=[(c,d),(u,v)]) k pr (fun x => ¬q x)
    (fun x i => not_congr (cq x (pf.symm.subset i))) qa (by simp [qc,qu])
  have pb : p u ↔ p a := j.2.2.1.trans eq.symm
  have ca : ¬(p c ↔ p a) := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact bad eq
    · exact bad (h.trans j.1)
    exact bad (pb.trans (h.symm.trans j.2.1))
  let w := fun x => q x ∧ ¬(p x ↔ p a)
  have wcl : Closed w (Y++R) := by
    have t : Closed w R := by
      intro f mf
      have z := cq f (pf.symm.subset (List.mem_append.mpr (.inr mf)))
      simp only [w,z,pr _ mf]
    have qv : q v := (cq (u,v) (pf.symm.subset (by simp))).mp qu
    simp only [Y,List.cons_append,List.nil_append,closedCons]
    refine ⟨?_,?_,?_,t⟩
    · simp [w,←j.1]
    · simp [w,qc,qv,j.2.1]
    simp [w,←eq,pb]
  have v1 := (endpoints best.1 cd).1
  have v2 := (endpoints best.1 cd).2
  have drop : mass (A++B) w < mass (A++B) q :=
    lessMass (fun _ i => i.1) v2 qd (fun t => t.2 j.1.symm)
  exact Nat.not_le_of_lt drop (s.2.2.2 _ w opt wcl ⟨c,v1,qc,ca⟩)

theorem reduction {n r : Nat} {hn : 0<n} (hr : 2*r<n)
    (start : ∃ A B F, Spans hn r (A++B) ∧ Factor A B (OrbAdj hn) F)
    (no : ¬BandCycle hn r) :
    ∃ A B F q, Spans hn r (A++B) ∧ Shortest A B (OrbAdj hn) F q ∧
      NonemptyOn (A++B) (fun x => ¬q x) := by
  obtain ⟨A,B,T,s,f⟩ := start
  obtain ⟨x,_,u,_⟩ := firstEdge hn hr
  obtain ⟨a,m,_⟩ := List.mem_map.mp (s.2.2 _ u)
  obtain ⟨W,b⟩ := bestExists f
  obtain ⟨F,q,t⟩ := chooseShortest b (q:=fun _ => True) (fun _ _ => Iff.rfl) ⟨a,m,trivial⟩
  refine ⟨A,B,F,q,s,t,?_⟩
  apply Classical.byContradiction; intro e
  have allq (v) (mv : v∈A++B) : q v := Classical.byContradiction (fun z => e ⟨v,mv,z⟩)
  have j : Joined (A++B) F := by
    intro p cl i mi y my pi
    apply Classical.byContradiction;intro py
    let l := fun v => q v ∧ p v
    have k : Closed l F := fun v mv => and_congr (t.2.1 v mv) (cl v mv)
    have d : mass (A++B) l < mass (A++B) q :=
      lessMass (fun _ h => h.1) my (allq _ my) (fun z => py z.2)
    exact Nat.not_le_of_lt d (t.2.2.2 _ l t.1 k ⟨i,mi,allq _ mi,pi⟩)
  have g := regular t.1.1.1 (nodup_map s.1) t.1.1.2.1 t.1.1.2.2.1
  apply no
  apply band_of_connected s (minSize g m) g j.connected
  intro v w z
  rcases z with h|h
  · exact t.1.1.2.2.2 _ h
  exact OrbAdj.symm _ _ (t.1.1.2.2.2 _ h)
end Merge

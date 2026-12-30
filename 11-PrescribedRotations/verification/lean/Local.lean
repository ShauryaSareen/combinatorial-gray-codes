import Rank
open Flux
namespace Merge
variable {V : Type} {A B : List V} {F R X Y Z : List (Arc V)} {e f : Arc V}
    {G : V → V → Prop}

theorem addStrict (inY : e∈Y) (apart : ¬Tied F e) : rk F<rk (Y++F) := by
  have z : e::F ⊆ Y++F := by
    intro u m;rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_append.mpr (.inl inY)
    · exact List.mem_append.mpr (.inr m)
  have := rkMono z
  rw [rk,if_neg apart] at this;omega

theorem obstruction (b : Best A B G F) (pf : F.Perm (X++R))
    (g : Factor A B G (Y++R)) (mem : e∈Y) (apart : ¬Tied F e) :
    ∃ p : V → Prop, Closed p (Y++R) ∧ ∃ a ∈ X, ¬(p a.1 ↔ p a.2) := by
  classical
  apply Classical.byContradiction
  intro bad
  have h : ∀ a∈X, Tied (Y++R) a := by
    intro a m p cl
    exact Classical.byContradiction fun t => bad ⟨p,cl,a,m,t⟩
  have le : Y++F ⊆ X++(Y++R) := by
    intro u m
    rcases List.mem_append.mp m with q|q
    · simp [q]
    rcases List.mem_append.mp (pf.subset q) with j|j <;> simp [j]
  have k := rkMono le
  rw [rkZero h] at k
  have := addStrict mem apart
  have := b.2 _ g
  omega

theorem rotateFactor (pf : F.Perm (X++R)) (f : Factor A B G F)
    (fst : (Y.map Prod.fst).Perm (X.map Prod.fst))
    (snd : (Y.map Prod.snd).Perm (X.map Prod.snd))
    (nd : (Y++R).Nodup) (u : ∀ a ∈ Y,G a.1 a.2) :
    Factor A B G (Y++R) := by
  have v := (pf.symm.map Prod.fst).trans f.2.1
  have w := (pf.symm.map Prod.snd).trans f.2.2.1
  rw [List.map_append] at v w
  refine ⟨nd,by rw [List.map_append];exact (fst.append_right _).trans v,
    by rw [List.map_append];exact (snd.append_right _).trans w,?_⟩
  intro a m
  rcases List.mem_append.mp m with i|i
  · exact u a i
  exact f.2.2.2 _ (pf.symm.subset (List.mem_append.mpr (.inr i)))

theorem separatedTie {a b : V} (h : Twice A B ((a,b)::X++R))
    (cl : Closed p R) (q : V → Prop) (cq : Closed q ((a,b)::X++R))
    (qa : q a) (ex : ∀ e ∈ X, ¬q e.1) : p a ↔ p b := by
  classical
  let u : Reserve.Cut V := fun a => decide (p a ∧ q a)
  have z := netEven h u
  have c : Closed (fun v => p v ∧ q v) (X++R) := by
    intro e m
    have j := cq e (List.mem_cons_of_mem _ m)
    rcases List.mem_append.mp m with m|m
    · simp [←j,ex e m]
    simp [j,cl e m]
  have d : ∀ T : List (Arc V), T ⊆ X++R → Reserve.net u T=0 := by
    intro T
    induction T with
    | nil => intro;rfl
    | cons e T ih =>
      intro t
      have v : u e.1=u e.2 := by simp only [u,c e (t List.mem_cons_self)]
      rw [Reserve.net,ih (fun _ i => t (List.mem_cons_of_mem _ i))]
      simp [Reserve.change,Reserve.val,v]
  have qb : q b := (cq _ List.mem_cons_self).mp qa
  rw [List.cons_append,Reserve.net,d _ (List.Subset.refl _)] at z
  by_cases x : p a <;> by_cases y : p b <;>
    simp [Reserve.change,Reserve.val,u,qa,qb,x,y] at z ⊢ <;> omega

/-- A six-edge alternating exchange hitting two old components.
The second component has two cuts. If their left ends are joined by
a retained path, the exchange must improve the component count. -/
theorem sixBlocked {a b c d u v : V}
    (best : Best A B G F)
    (pf : F.Perm ([(a,b),(c,d),(u,v)]++R))
    (q : V → Prop) (cq : Closed q F) (qa : q a) (qc : ¬q c) (qu : ¬q u)
    (nd : ([(a,d),(c,v),(u,b)]++R).Nodup)
    (ad : G a d) (cv : G c v) (ub : G u b) : ¬Tied R (c,u) := by
  intro link
  let Y : List (Arc V) := [(a,d),(c,v),(u,b)]
  have next : Factor A B G (Y++R) := by
    refine rotateFactor pf best.1 (.refl _) ?_ nd ?_
    · exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _) |>.symm
    · intro e m
      simp only [Y,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> assumption
  have apart : ¬Tied F (a,d) := by
    intro h
    have k : (c,d)∈F := pf.symm.subset (by simp)
    exact qc ((cq _ k).mpr ((h _ cq).mp qa))
  obtain ⟨p,cl,e,m,bad⟩ := obstruction best pf next List.mem_cons_self apart
  have j : (p a ↔ p d) ∧ (p c ↔ p v) ∧ (p u ↔ p b) ∧ Closed p R := by
    simpa only [Y,List.cons_append,List.nil_append,closedCons] using cl
  have pr := j.2.2.2
  have k : Twice A B ([(a,b),(c,d),(u,v)]++R) :=
    ⟨(pf.symm.map _).trans best.1.2.1,(pf.symm.map _).trans best.1.2.2.1⟩
  have eq := separatedTie (X:=[(c,d),(u,v)]) k pr q
    (fun x i => cq x (pf.symm.subset i)) qa (by simp [qc,qu])
  have t : p c ↔ p u := link p pr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> simp only at bad <;> grind
end Merge

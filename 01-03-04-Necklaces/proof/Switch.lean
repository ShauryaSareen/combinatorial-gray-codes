import Correct
namespace Flux
open DD
variable {V : Type} {A B S : List V} {R T F : List (Arc V)} {a b c d : V}

def Closed (p : V → Prop) (T : List (Arc V)) := ∀ e ∈ T, p e.1 ↔ p e.2
def Joined (S : List V) (T : List (Arc V)) :=
  ∀ p : V → Prop, Closed p T → ∀ u ∈ S, ∀ v ∈ S, p u → p v

theorem Joined.connected (h : Joined S T) : Connected S (Link T) := by
  intro l sub ne step
  obtain ⟨a,m⟩ : ∃ x, x∈l := by cases l <;> simp_all
  apply fun {_} t => h (· ∈ l) ?_ _ (sub m) _ t m
  intro e he
  exact ⟨fun hx => step _ hx _ (.inl he),fun hy => step _ hy _ (.inr he)⟩

theorem closedCons {p : V → Prop} :
    Closed p ((a,b)::R) ↔ ((p a ↔ p b) ∧ Closed p R) := by
  simp [Closed]

theorem separation (h : Joined S ((a,b)::(c,d)::(a,d)::(c,b)::T))
    (no : ¬Joined S ((a,b)::(c,d)::T)) :
    ∃ p : V → Prop, Closed p T ∧ (p a ↔ p b) ∧ (p c ↔ p d) ∧ ¬ (p a ↔ p c) := by
  classical
  apply Classical.byContradiction
  intro bad
  apply no
  intro p cl
  rw [closedCons, closedCons] at cl
  have s : p a ↔ p c := Classical.byContradiction fun ne => bad ⟨p,cl.2.2,cl.1,cl.2.1,ne⟩
  apply h p
  simp only [closedCons]
  exact ⟨cl.1,cl.2.1,s.trans cl.2.1,s.symm.trans cl.1,cl.2.2⟩

theorem permTotal (p : V → Int) (h : A.Perm B) : total p A = total p B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]
  | swap => simp [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

def Twice (A B : List V) (F : List (Arc V)) :=
  (F.map Prod.fst).Perm (A++A) ∧ (F.map Prod.snd).Perm (B++B)

theorem splitChoice (bal : Twice A B ((a,b)::(c,d)::R)) (sub : R ⊆ T)
    (h : Joined (A++B) ((a,b)::(c,d)::(a,d)::(c,b)::T)) :
    Joined (A++B) ((a,b)::(c,d)::T) ∨ Joined (A++B) ((a,d)::(c,b)::T) := by
  classical
  by_cases x : Joined (A++B) ((a,b)::(c,d)::T)
  · exact .inl x
  right
  apply Classical.byContradiction
  intro y
  obtain ⟨p,hp,pb,pd,pn⟩ := separation h x
  have h' : Joined (A++B) ((a,d)::(c,b)::(a,b)::(c,d)::T) := by
    intro u cl
    simp only [closedCons] at cl
    exact h u (by simp only [closedCons];exact ⟨cl.2.2.1,cl.2.2.2.1,cl.1,cl.2.1,cl.2.2.2.2⟩)
  obtain ⟨q,hq,qd,qb,qn⟩ := separation h' y
  let f : V → Int := fun z => if (p z ↔ p a) ∧ (q z ↔ q a) then 1 else 0
  have eq : total f (R.map Prod.fst) = total f (R.map Prod.snd) := by
    suffices R.map (fun e => f e.1) = R.map (fun e => f e.2) by
      have g : ∀ l : List V, total f l = (l.map f).sum := by
        intro l;induction l <;> simp_all only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      simpa [g,List.map_map,Function.comp_def] using congrArg List.sum this
    apply List.map_congr_left
    intro e m
    simp [f,hp e (sub m),hq e (sub m)]
  have nc : ¬(p c ↔ p a) := fun e => pn e.symm
  have nd : ¬(p d ↔ p a) := fun e => nc (pd.trans e)
  have nb : ¬(q b ↔ q a) := fun e => qn (qb.trans e).symm
  have fa : f a=1 := by simp [f]
  have fb : f b=0 := by simp [f,nb]
  have fc : f c=0 := by simp [f,nc]
  have fd : f d=0 := by simp [f,nd]
  have l := permTotal f bal.1
  have r := permTotal f bal.2
  simp only [List.map_cons,total,totalAppend,fa,fb,fc,fd] at l r
  omega

theorem repeatArc (bad : ¬F.Nodup) : ∃ a b R, F.Perm ((a,b)::(a,b)::R) := by
  classical
  induction F with
  | nil => simp at bad
  | cons e F ih =>
    obtain ⟨a,b⟩ := e
    by_cases m : (a,b) ∈ F
    · exact ⟨_,_,_,(List.perm_cons_erase m).cons _⟩
    obtain ⟨c,d,R,p⟩ := ih (fun h => bad (List.nodup_cons.mpr ⟨m,h⟩))
    exact ⟨c,d,(a,b)::R,(p.cons _).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons _))⟩

theorem Joined.simple (h : Joined (A++B) F) (bal : Twice A B F)
    (ns : (A++B).Nodup) (sz : 3≤(A++B).length) : F.Nodup := by
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,R,g⟩ := repeatArc bad
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp ns
  have l := ((g.symm.map Prod.fst).trans bal.1).count_eq a
  have r := ((g.symm.map Prod.snd).trans bal.2).count_eq b
  simp only [List.map_cons,List.count_cons_self,List.count_append,na.count,nb.count] at l r
  have ma : a∈A := by split at l <;> simp_all only <;> omega
  have mb : b∈B := by split at r <;> simp_all only <;> omega
  rw [if_pos ma] at l
  rw [if_pos mb] at r
  have cl : Closed (fun z => z∈[a,b]) F := by
    intro e m
    have w := g.subset m
    simp only [List.mem_cons] at w
    rcases w with rfl|rfl|w
    · simp
    · simp
    have x := List.mem_map_of_mem (f:=Prod.fst) m
    have y := List.mem_map_of_mem (f:=Prod.snd) m
    have xa : e.1 ∈ A := by simpa using bal.1.subset x
    have yb : e.2 ∈ B := by simpa using bal.2.subset y
    have ne : e.1≠a := by
      intro eq
      have u := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.fst) w)
      rw [eq] at u
      omega
    have ne' : e.2≠b := by
      intro eq
      have u := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=Prod.snd) w)
      rw [eq] at u
      omega
    simp [ne,ne',dis _ xa _ mb,Ne.symm (dis _ ma _ yb)]
  have sub : A++B ⊆ [a,b] := fun {_} m => h _ cl a (by simp [ma]) _ m (by simp)
  have w := sizeBound ns sub
  simp at w; simp at sz;omega

/-- The first list chooses the straight option in every switch. The second
is the union of the options. Multiplicities in either list are allowed. -/
inductive Board : List (Arc V) → List (Arc V) → Prop where
| fixed {K} : Board K K
| add {a b c d R T} : Board R T →
    Board ((a,b)::(c,d)::R) ((a,b)::(c,d)::(a,d)::(c,b)::T)

theorem Board.inc (h : Board R T) : R ⊆ T := by
  induction h with
  | fixed => exact List.Subset.refl _
  | add _ ih =>
    intro e m
    simp only [List.mem_cons] at m ⊢
    exact m.imp_right (fun x => x.imp_right (fun y => .inr (.inr (ih y))))

theorem Board.resolve (board : Board R T) (K : List (Arc V))
    (bal : Twice A B (R++K)) (h : Joined (A++B) (T++K)) :
    ∃ W, W ⊆ T++K ∧ Twice A B W ∧ Joined (A++B) W := by
  induction board generalizing K with
  | fixed => exact ⟨_,List.Subset.refl _,bal,h⟩
  | @add a b c d R T b0 ih =>
    have s : R++K ⊆ T++K := by
      intro e m
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_left (fun t => b0.inc t))
    simp only [List.cons_append] at bal h ⊢
    have aux : ∀ u v, Twice A B ((a,u)::(c,v)::(R++K)) →
        Joined (A++B) ((a,u)::(c,v)::(T++K)) →
        ∃ W, W ⊆ ((a,u)::(c,v)::(T++K)) ∧ Twice A B W ∧ Joined (A++B) W := by
      intro u v nb j
      have pe (l : List (Arc V)) : (l++(a,u)::(c,v)::K).Perm ((a,u)::(c,v)::(l++K)) :=
        List.perm_append_comm.trans (by simp only [List.cons_append];exact
          (List.perm_append_comm.cons _).cons _)
      obtain ⟨W,x,y,z⟩ := ih ((a,u)::(c,v)::K)
        ⟨((pe R).map Prod.fst).trans nb.1,((pe R).map Prod.snd).trans nb.2⟩
        (fun p cl => j p (fun e m => cl e ((pe T).symm.subset m)))
      exact ⟨W,x.trans (pe T).subset,y,z⟩
    rcases splitChoice bal s h with u|u
    · obtain ⟨W,x,y,z⟩ := aux _ _ bal u
      refine ⟨W,x.trans ?_,y,z⟩
      intro e m
      simp only [List.mem_cons] at m ⊢
      exact m.imp_right (fun q => q.imp_right (fun t => .inr (.inr t)))
    · have nb : Twice A B ((a,d)::(c,b)::(R++K)) :=
        ⟨bal.1,(List.Perm.swap _ _ _).trans bal.2⟩
      obtain ⟨W,x,y,z⟩ := aux _ _ nb u
      exact ⟨W,x.trans (fun {_} m => .tail _ (.tail _ m)),y,z⟩

theorem connectedRounding (board : Board R T) (bal : Twice A B R)
    (h : Joined (A++B) T) (ns : (A++B).Nodup) (sz : 3≤(A++B).length) :
    ∃ W, W ⊆ T ∧ W.Nodup ∧ Twice A B W ∧ Connected (A++B) (Link W) := by
  obtain ⟨W,s,t,j⟩ := board.resolve [] (A:=A) (B:=B) (by simpa) (by simpa)
  exact ⟨W,by simpa using s,j.simple t ns sz,t,j.connected⟩

theorem X09_from_switches {n r : Nat} {hn : 0<n} {A B : List (Word n)}
    {R T : List (Arc (Word n))} (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (board : Board R T) (bal : Twice A B R) (h : Joined (A++B) T)
    (edges : ∀ e ∈ T, OrbAdj hn e.1 e.2) : BandCycle hn r := by
  have ns := DD.nodup_map span.1
  obtain ⟨W,s,d,t,j⟩ := connectedRounding board bal h ns sz
  apply band_of_connected span sz (regular d ns t.1 t.2) j
  intro a b g
  rcases g with u|u
  · exact edges _ (s u)
  · exact OrbAdj.symm _ _ (edges _ (s u))
end Flux

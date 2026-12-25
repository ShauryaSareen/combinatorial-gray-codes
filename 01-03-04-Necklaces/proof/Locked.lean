import Attachment
namespace Flux
open DD
variable {V : Type} {A B : List V} {R T : List (Arc V)}
theorem Board.resolveLocked (board : Board R T) (K : List (Arc V))
    (bal : Twice A B (R++K)) (h : Joined (A++B) (T++K)) :
    ∃ W, K ⊆ W ∧ W ⊆ T++K ∧ Twice A B W ∧ Joined (A++B) W := by
  induction board generalizing K with
  | fixed => exact ⟨_,fun {_} m => List.mem_append_right _ m,List.Subset.refl _,bal,h⟩
  | @add a b c d R T b0 ih =>
    have s : R++K ⊆ T++K := by
      intro e m
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_left (fun t => b0.inc t))
    simp only [List.cons_append] at bal h ⊢
    have aux : ∀ u v, Twice A B ((a,u)::(c,v)::(R++K)) →
        Joined (A++B) ((a,u)::(c,v)::(T++K)) →
        ∃ W, K ⊆ W ∧ W ⊆ ((a,u)::(c,v)::(T++K)) ∧ Twice A B W ∧ Joined (A++B) W := by
      intro u v nb j
      have pe (l : List (Arc V)) : (l++(a,u)::(c,v)::K).Perm ((a,u)::(c,v)::(l++K)) :=
        List.perm_append_comm.trans (by simp only [List.cons_append];exact
          (List.perm_append_comm.cons _).cons _)
      obtain ⟨W,kp,x,y,z⟩ := ih ((a,u)::(c,v)::K)
        ⟨((pe R).map Prod.fst).trans nb.1,((pe R).map Prod.snd).trans nb.2⟩
        (fun p cl => j p (fun e m => cl e ((pe T).symm.subset m)))
      exact ⟨W,(fun {_} m => kp (.tail _ (.tail _ m))),x.trans (pe T).subset,y,z⟩
    rcases splitChoice bal s h with u|u
    · obtain ⟨W,kp,x,y,z⟩ := aux _ _ bal u
      refine ⟨W,kp,x.trans ?_,y,z⟩
      intro e m
      simp only [List.mem_cons] at m ⊢
      exact m.imp_right (fun q => q.imp_right (fun t => .inr (.inr t)))
    · have nb : Twice A B ((a,d)::(c,b)::(R++K)) :=
        ⟨bal.1,(List.Perm.swap _ _ _).trans bal.2⟩
      obtain ⟨W,kp,x,y,z⟩ := aux _ _ nb u
      exact ⟨W,kp,x.trans (fun {_} m => .tail _ (.tail _ m)),y,z⟩

/-- All edges use the same A-to-B orientation. K is outside every switch. -/
theorem locked {P Q K : List (Arc V)} {G : V → V → Prop}
    (board : Board R T) (bal : Twice A B (R++K))
    (j : Joined (A++B) (T++K)) (nd : (A++B).Nodup) (sz : 3≤(A++B).length)
    (keep : P ⊆ K) (safe : ∀ e∈T++K, G e.1 e.2 ∧ e∉Q) :
    ∃ W, P ⊆ W ∧ (∀ e∈W, e∉Q) ∧ Factor A B G W ∧ Connected (A++B) (Link W) := by
  obtain ⟨W,u,v,t,c⟩ := board.resolveLocked K bal j
  exact ⟨W,keep.trans u,fun e m => (safe e (v m)).2,
    ⟨c.simple t nd sz,t.1,t.2,fun e m => (safe e (v m)).1⟩,c.connected⟩

theorem lockedPlan {n r : Nat} {hn : 0<n} {A B : List (Word n)}
    {P Q K R T : List (Arc (Word n))} {part : Word n → Word n}
    {level : Word n → Nat} {root : Word n → Prop} {anchor : Word n}
    (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (board : Board R T) (bal : Twice A B (R++K))
    (plan : Attach.Plan (A++B) (T++K) part level root anchor)
    (keep : P ⊆ K) (safe : ∀ e∈T++K, OrbAdj hn e.1 e.2 ∧ e∉Q) :
    BandCycle hn r ∧ ∃ W, P ⊆ W ∧ (∀ e∈W, e∉Q) ∧
      Factor A B (OrbAdj hn) W ∧ Connected (A++B) (Link W) := by
  have nd := DD.nodup_map span.1
  have ans := locked board bal plan.joined nd sz keep safe
  refine ⟨?_,ans⟩
  obtain ⟨W,_,_,⟨d,l,v,g⟩,c⟩ := ans
  apply band_of_connected span sz (regular d nd l v) c
  intro a b e
  exact e.elim (fun h => g _ h) (fun h => OrbAdj.symm _ _ (g _ h))
end Flux
#print axioms Flux.Board.resolveLocked
#print axioms Flux.locked
#print axioms Flux.lockedPlan

import Shortcut
open DD Flux Merge Reserve
namespace Universal
variable {V : Type} {A B : List V} {F T : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b u v : V}

/-- The two pairs are degree deficits. They need not be legal edges.
In particular T can already contain changes to both original paths. -/
structure TwoPaths (A B : List V) (G : V → V → Prop) (F : List (Arc V))
    (q : V → Prop) (T : List (Arc V)) (a b u v : V) : Prop where
  inside : q a ∧ q b
  outside : ¬q u ∧ ¬q v
  degrees : Twice A B ((a,b)::(u,v)::T)
  valid : ∀ e∈T,G e.1 e.2
  keep : Preserves (Shore (A++B) q) F T
  residue : ∀ x∈A++B,∀ y∈A++B,q x → q y →
    ¬Tied T (a,x) → ¬Tied T (a,y) → Tied T (x,y)

/-- Even if one residual component is left inside q, a splice is impossible. -/
theorem noSplice (opt : Extremal A B G F q) (h : TwoPaths A B G F q T a b u v)
    (exit : G a v) : ¬G u b := by
  intro back
  let Y := (a,v)::(u,b)::T
  have cy : Cover A B G Y := by
    refine ⟨⟨h.degrees.1,(List.Perm.swap _ _ _).trans h.degrees.2⟩,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|k
    · exact exit
    rcases List.mem_cons.mp k with rfl|l
    · exact back
    exact h.valid _ l
  have sub : T ⊆ Y := fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  have keep : Preserves (Shore (A++B) q) F Y :=
    fun x y hx hy z => tiedMono (h.keep x y hx hy z) sub
  have j : (a,v)∈Y := List.mem_cons_self
  have sh : Shore (A++B) q v := ⟨(cy.ends j).2,h.outside.2⟩
  have avoid (x) (hx : Isolated (A++B) q Y x) : q x ∧ ¬Tied T (a,x) :=
    ⟨Classical.byContradiction fun z => hx.2 x ⟨hx.1,z⟩ (tieSelf _ _),
      fun z => hx.2 v sh (transTie (revTie (tiedMono z sub)) (tiedMem j))⟩
  obtain ⟨x,y,hx,hy,bad⟩ := twoIslands opt cy keep ⟨a,(cy.ends j).1,h.inside.1,v,sh,tiedMem j⟩
  exact bad (tiedMono (h.residue x hx.1 y hy.1 (avoid _ hx).1 (avoid _ hy).1
    (avoid _ hx).2 (avoid _ hy).2) sub)

end Universal
#print axioms Universal.noSplice

namespace Universal
variable {V : Type} {A B : List V} {F T R : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b u v x y : V}

/-- Pósa rotation. Deleting xy leaves x on the u side. Adding uy therefore
restores every old connection, with x as the new exposed end. -/
theorem rotateReach (pf : T.Perm ((x,y)::R)) (side : Tied R (u,x))
    {z : Arc V} (k : Tied T z) : Tied ((u,y)::R) z := by
  intro p cl
  apply k
  intro e m
  rcases List.mem_cons.mp (pf.subset m) with rfl|j
  · have eq : p u ↔ p x := side p fun f t => cl f (List.mem_cons_of_mem _ t)
    exact eq.symm.trans (cl _ List.mem_cons_self)
  exact cl e (List.mem_cons_of_mem _ j)

theorem TwoPaths.rotate (h : TwoPaths A B G F q T a b u v)
    (pf : T.Perm ((x,y)::R)) (side : Tied R (u,x)) (ex : ¬q x) (new : G u y) :
    TwoPaths A B G F q ((u,y)::R) a b x v := by
  have i := ((pf.symm.map Prod.fst).cons u).cons a
  have j := ((pf.symm.map Prod.snd).cons v).cons b
  have tr {e} := fun z : Tied T e => rotateReach pf side z
  refine ⟨h.inside,⟨ex,h.outside.2⟩,
    ⟨((List.Perm.swap _ _ _).cons a).trans (i.trans h.degrees.1),j.trans h.degrees.2⟩,
    ?_,fun z w mz mw k => tr (h.keep _ _ mz mw k),?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|l
    · exact new
    exact h.valid _ (pf.symm.subset (List.mem_cons_of_mem _ l))
  intro z mz w mw qz qw nz nw
  exact tr (h.residue z mz w mw qz qw (fun k => nz (tr k)) (fun k => nw (tr k)))

theorem TwoPaths.rotateInside (h : TwoPaths A B G F q T a b u v)
    (pf : T.Perm ((x,y)::R)) (side : Tied R (a,x)) (inC : q x) (new : G a y) :
    TwoPaths A B G F q ((a,y)::R) x b u v := by
  have i := ((pf.symm.map Prod.fst).cons u).cons a
  have j := ((pf.symm.map Prod.snd).cons v).cons b
  have tr {e} := fun z : Tied T e => rotateReach pf side z
  have t : (x::u::a::R.map Prod.fst).Perm (a::u::x::R.map Prod.fst) :=
    (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  refine ⟨⟨inC,h.inside.2⟩,h.outside,
    ⟨t.trans (i.trans h.degrees.1),j.trans h.degrees.2⟩,
    ?_,fun z w mz mw k => tr (h.keep _ _ mz mw k),?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|l
    · exact new
    exact h.valid _ (pf.symm.subset (List.mem_cons_of_mem _ l))
  intro z mz w mw qz qw nz nw
  have xa : Tied ((a,y)::R) (x,a) := revTie (tiedExtra side)
  exact tr (h.residue z mz w mw qz qw (fun k => nz (transTie xa (tr k)))
    (fun k => nw (transTie xa (tr k))))
end Universal
#print axioms Universal.TwoPaths.rotate
#print axioms Universal.TwoPaths.rotateInside

import Switch
open DD Flux
namespace Attach
variable {V : Type} {S : List V} {T : List (Arc V)}

/-- A verified link can use any support edge, in either direction. -/
inductive Via (T : List (Arc V)) : V → V → Prop where
  | stay (a) : Via T a a
  | step {a b} : (a,b)∈T → Via T a b
  | rev {a b} : Via T a b → Via T b a
  | join {a b c} : Via T a b → Via T b c → Via T a c

theorem Via.agree {x y : V} (h : Via T x y) {p : V → Prop} (cl : Closed p T) :
    p x ↔ p y := by
  induction h with
  | stay => exact Iff.rfl
  | step m => exact cl _ m
  | rev _ ih => exact ih.symm
  | join _ _ i j => exact i.trans j

/-- Every vertex reaches its piece representative. Each represented piece
has a support link into a lower ranked piece, or into the root set.
All roots have certified links to the anchor. No ordering is imposed on
edges not used as parent links. -/
structure Plan (S : List V) (T : List (Arc V)) (part : V → V)
    (level : V → Nat) (root : V → Prop) (anchor : V) : Prop where
  internal : ∀ x∈S, Via T x (part x)
  parent : ∀ x∈S, root (part x) ∨
    ∃ u∈S, ∃ v∈S, part u=part x ∧ level (part v)<level (part x) ∧ Link T u v
  roots : ∀ x∈S, root (part x) → Via T (part x) anchor

variable {part : V → V} {level : V → Nat} {root : V → Prop} {anchor : V}

theorem Plan.reaches (h : Plan S T part level root anchor) {x : V} (m : x∈S) :
    Via T x anchor := by
  induction ht : level (part x) using Nat.strongRecOn generalizing x with
  | ind k ih =>
    apply Via.join (h.internal x m)
    rcases h.parent x m with r|⟨u,mu,v,mv,e,t,z⟩
    · exact h.roots _ m r
    rw [ht] at t
    have j : Via T u v := z.elim (fun a => .step a) (fun a => .rev (.step a))
    rw [←e]
    exact (h.internal u mu).rev.join (j.join (ih _ t mv rfl))

theorem Plan.joined (h : Plan S T part level root anchor) : Joined S T := by
  intro p cl x mx y my px
  exact ((h.reaches my).agree cl).mpr (((h.reaches mx).agree cl).mp px)

theorem X09_from_plan {n r : Nat} {hn : 0<n} {A B : List (Word n)}
    {R T : List (Arc (Word n))} {part : Word n → Word n} {level : Word n → Nat}
    {root : Word n → Prop} {anchor : Word n}
    (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (board : Board R T) (bal : Twice A B R)
    (h : Plan (A++B) T part level root anchor)
    (edges : ∀ e∈T, OrbAdj hn e.1 e.2) : BandCycle hn r :=
  X09_from_switches span sz board bal h.joined edges
end Attach
#print axioms Attach.Plan.joined
#print axioms Attach.X09_from_plan

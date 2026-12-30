import AuditBase
open DD Flux
namespace Dispatch
/-- The same repaired representative list must serve all of the requested edges. -/
structure Protected {n : Nat} (hn : 0<n) (keep : Word n → Bool)
    (Q P : List (Word n)) : Prop where
  order : Ordered hn Q
  spans : Spans hn 0 Q
  perm : P.Perm Q
  path : ∃ a b, Route (OrbAdj hn) a P b
  stable : Preserves keep Q P

/-- Run lengths alternate ones then zeros. Validity and the chosen cyclic start are separate facts. -/
def runs : List Nat → List Bool
  | [] => []
  | [a] => List.replicate a true
  | a::b::s => List.replicate a true ++ List.replicate b false ++ runs s

def encodes {n : Nat} (s : List Nat) (w : Word n) : Prop :=
  s ≠ [] ∧ s.length % 2 = 0 ∧ (∀ a ∈ s, 0<a) ∧ runs s = List.ofFn w

structure BandData {n : Nat} (hn : 0<n) (r : Nat) where
  A : List (Word n)
  B : List (Word n)
  R : List (Arc (Word n))
  T : List (Arc (Word n))

variable {n r : Nat} {hn : 0<n} (d : BandData hn r)
structure Valid : Prop where
  span : Spans hn r (d.A++d.B)
  size : 3 ≤ (d.A++d.B).length
  choices : Board d.R d.T
  degree : Twice d.A d.B d.R
  legal : ∀ e ∈ d.T, OrbAdj hn e.1 e.2

def Linked : Prop :=
  ∃ part level root anchor, Attach.Plan (d.A++d.B) d.T part level root anchor

theorem finish (v : Valid d) (c : Linked d) : BandCycle hn r := by
  obtain ⟨_,_,_,_,p⟩ := c
  exact Attach.X09_from_plan v.span v.size v.choices v.degree p v.legal
end Dispatch
#print axioms Dispatch.finish

namespace Dispatch
open DD.Blocks
/-- Job 01 may use the final filter without rebuilding the P17 repair induction. -/
theorem protectedBase {n : Nat} (hn : 0<n) (odd : n%2=1) :
    ∃ Q P, Protected hn (DD.Blocks.keep (n:=n) []) Q P := by
  obtain ⟨l,a,b,O,S,R⟩ := jobRoute hn odd
  obtain ⟨q,u,s,c⟩ := queue O
  rw [covered hn c] at R
  obtain ⟨t,p,r,h⟩ := finishSafe O s u (List.Perm.refl _) ⟨rfl,fun _ _ _ _ g => g⟩ R
  exact ⟨l,t,O,S,p,⟨a,b,r⟩,h⟩
end Dispatch
#print axioms Dispatch.protectedBase
#print axioms Forward.X09_from_forward
#print axioms RunWords.split_adj

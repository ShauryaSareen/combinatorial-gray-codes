import Wider
import Tagged
namespace Literal
open DD Eight Eight.Halves
namespace Small
abbrev H := Bool × Bool
abbrev A := H × H
def E : A → A → Prop := edge (BitStep (·≠·))
def R : A → A → Prop := Halves.equiv (more (!·))
def a : A := ((false,false),(false,false))
def b : A := ((false,false),(true,false))
def c : A := ((false,false),(false,true))
def d : A := ((false,false),(true,true))
def f : A := ((false,true),(true,false))
def g : A := ((false,true),(false,true))
def s := [a,b,c,d,f,g]

theorem tr : Transversal (·∈s) R := by
  constructor
  · rintro ⟨⟨x,y⟩,z,w⟩
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [s,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
        exists_eq_left] <;> simp [R,Halves.equiv,neg,more,a,b,c,d,f,g,Prod.swap]
  intro x y h k t
  simp only [s,List.mem_cons,List.not_mem_nil,or_false] at h k
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert t <;> simp [R,Halves.equiv,neg,more,a,b,c,d,f,g,Prod.swap]

theorem tiny : (sq (strings 4)).cyclic := by
  let e := bothHalves (addBit (oddBlock 0).b)
  apply sqMap e.back
  change Instance.cyclic ⟨A,short E,R⟩
  have ab : short E a b := .inl (by unfold E edge BitStep; decide)
  have bc : short E b c := .inr ⟨a,by unfold E edge BitStep; decide,by unfold E edge BitStep; decide⟩
  have cd : short E c d := .inl (by unfold E edge BitStep; decide)
  have df : short E d f := .inr ⟨b,by unfold E edge BitStep; decide,by unfold E edge BitStep; decide⟩
  have fg : short E f g := .inr ⟨((false,true),(false,false)),by unfold E edge BitStep; decide,
    by unfold E edge BitStep; decide⟩
  have ga : short E g a := .inr ⟨c,by unfold E edge BitStep; decide,by unfold E edge BitStep; decide⟩
  exact ⟨s,a,g,show s.Nodup by decide,tr,
    (Route.one a).join ab ((Route.one b).join bc ((Route.one c).join cd
      ((Route.one d).join df ((Route.one f).join fg (.one g))))),ga⟩
end Small

theorem twoChanges (n : Nat) (big : 3≤n) : Cycle n two := by
  apply closeTwo big
  by_cases o : n%2=1
  · rw [show n=2*((n/2-1)+1)+1 by omega]
    exact oddWide _
  by_cases b : n%4=2
  · obtain ⟨e⟩ := transport n (by omega)
    exact extendCyclic (E:=one) (F:=short one) (R:=orbit Fin.rev)
      (fun _ _ => Or.inl) (e.back.closed (Eight.cyclicNeckties n (by omega) b))
  by_cases h : n=4
  · subst n; exact Small.tiny
  rw [show n=2*(2*(n/4-2)+1+1+1+1) by omega]
  exact evenWide _
end Literal

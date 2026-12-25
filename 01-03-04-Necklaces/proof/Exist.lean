import Narrow
open DD Flux
namespace BandFlow
variable {n r : Nat} {hn : 0<n}

theorem firstEdge (hn : 0<n) (hr : 2*r<n) :
    ∃ x y : Word n, band r x ∧ band r y ∧ OrbAdj hn x y := by
  let x : Word n := fun i => decide (i.val<r)
  let j : Fin n := ⟨r,by omega⟩
  have w : weight x=r := by
    let p : Nat → Bool := fun i => decide (i<r)
    have e : List.range n=List.range r++(List.range (n-r)).map (fun i => r+i) := by
      rw [←List.range_add,Nat.add_sub_of_le (by omega : r≤n)]
    have a : (List.range r).filter p=List.range r := by
      apply List.filter_eq_self.mpr;intro i m;exact decide_eq_true (List.mem_range.mp m)
    have b : ((List.range (n-r)).map (fun i => r+i)).filter p=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i m
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
      simp [p]
    have g : ((List.range n).filter p).length=r := by
      rw [e,List.filter_append,a,b,List.append_nil,List.length_range]
    rw [←finValues,List.filter_map,List.length_map] at g
    exact g
  have t : weight (changeBit x j)=r+1 :=
    ((changeWeight x j).2 (by simp [x,j])).symm.trans (by rw [w])
  exact ⟨x,changeBit x j,by unfold band;omega,by unfold band;omega,
    0,0,by rw [rot_nil,rot_nil];exact bitEdge _ _ _⟩

theorem Covered.spanning (cov : Covered hn r) (hr : 2*r<n) :
    ∃ (S : List (Word n)) (E : Word n → Word n → Prop),
      Spans hn r S ∧ Regular S E ∧ ∀ a b, E a b → OrbAdj hn a b := by
  obtain ⟨x,y,u,v,e⟩ := firstEdge hn hr
  obtain ⟨A,B,F,s,⟨d,l,k,t⟩,_⟩ := cov _ _ u v e
  refine ⟨A++B,Link F,s,regular d (nodup_map s.1) l k,?_⟩
  intro a b z
  rcases z with j|j
  · exact t _ j
  · exact OrbAdj.symm _ _ (t _ j)
end BandFlow

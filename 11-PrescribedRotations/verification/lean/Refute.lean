import Protected
namespace DD.Blocks
private theorem constantBig (b : Bool) : Big (fun _ => b) := by
  rintro i ⟨k,h⟩
  exact h.ne rfl

theorem constantsOutside {n : Nat} (b : Bool) (J : Job n) :
    ¬ J.D.Zone J.m (fun _ => b) := by
  intro z
  have d := J.D.long
  cases b with
  | false =>
    apply J.D.zoneLo J.size z
    refine ⟨0,fun i h => by omega,?_,rfl⟩
    simp [flip,loop,show 0 ≠ J.h by omega,J.D.headA]
  | true =>
    rcases J.D.zoneSign J.size (constantBig true) rfl z with h|h
    · obtain ⟨y,r,e⟩ := h.prime
      have f : y = fun _ => true := by
        funext i
        rw [← r.2.1.bit i]
        exact (e _ (Nat.mod_lt i r.1)).symm
      subst y
      have := r.2.2 1 (by decide) rfl
      omega
    · have bad : true = false := h 1 (by decide) (by omega)
      contradiction

theorem noProtectedRoute {n : Nat} (hn : 0<n) : ¬ ProtectedRoute n hn := by
  intro H
  obtain ⟨l,c,o,_⟩ := H (fun w => ∃ b : Bool, w = fun _ => b)
    (by rintro _ ⟨b,rfl⟩; exact ⟨constantBig b,rfl,constantsOutside b⟩)
  obtain ⟨i,j,ij,_,a⟩ := o (fun _ => true) (fun _ => false) ⟨true,rfl⟩ ⟨false,rfl⟩
    ⟨0,fun i h => by omega,by decide,rfl⟩
  have eq := a.posEq (j:=0) ⟨by simp,rfl⟩ c.1
  omega
#print axioms noProtectedRoute
end DD.Blocks

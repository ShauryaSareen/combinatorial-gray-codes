import Maximal
namespace Gray06E
open Gray06D

/-- No Hamiltonicity input is needed for the orbit-count formula. -/
theorem full_count {n : Nat} (hn : 1 < n) :
    F n = n * (representatives (ring n) (free (ring n))).length := by
  let R := representatives (ring n) (free (ring n))
  let A := cyclic_ring hn
  have nd : R.Nodup := List.nodup_range.sublist List.filter_sublist
  have nd' : (develop (rot n) R n).Nodup := by
    apply develop_nodup nd
    intro i hi j hj x hx y hy e
    have h := A.rep_iff.mp hx
    have xy := A.rep_eq h.2 (A.rep_iff.mp hy).2 e
    subst y
    exact ⟨A.free_disjoint h.1 hi hj e,rfl⟩
  have mem : ∀ x, x ∈ develop (rot n) R n ↔ x ∈ freeList (ring n) := by
    intro x
    rw [develop_mem,mem_free]
    constructor
    · rintro ⟨i,_,y,hy,rfl⟩
      exact A.invariant (A.rep_iff.mp hy).1 _
    · intro hx
      obtain ⟨y,hy,j,hj,e⟩ := A.exists_rep hx
      exact ⟨((ring n).period-j)%(ring n).period,Nat.mod_lt _ A.pos,y,hy,by rw [← e,← A.reduce,A.undo hj]⟩
  have h := count_bound nd' (show develop (rot n) R n ⊆ freeList (ring n)
    from fun {x} h => (mem x).mp h)
  have h' := count_bound (List.nodup_range.sublist List.filter_sublist)
    (show freeList (ring n) ⊆ develop (rot n) R n from fun {x} h => (mem x).mpr h)
  rw [develop_length] at h h'
  exact Nat.le_antisymm h' h

theorem optimal_at_unit {n u : Nat} (hn : 1 < n) (hu : u < n)
    (unit : Nat.Coprime u n) {P : List Nat}
    (perm : P.Perm (representatives (ring n) (free (ring n)))) (nonempty : P ≠ [])
    (lift : Lift (ring n) P u) :
    ∃ B, let R := develop (track (rot n) u) B n
         RawCycle (FreeWord (ring n)) R ∧ SingleTrack n R ∧ R.length = F n := by
  obtain ⟨B,lb,h,t⟩ := generatorCode hn hu unit perm nonempty lift
  refine ⟨B,h,t,?_⟩
  rw [develop_length,lb,perm.length_eq,full_count hn]

/-- A simple raw Hamilton cycle on precisely the free words arises for every
unit offset from an all-offset order. -/
theorem optimal_from_universal {n : Nat} (hn : 1 < n) {P : List Nat}
    (nonempty : P ≠ []) (univ : Universal (ring n) (free (ring n)) P) :
    ∀ u < n, Nat.Coprime u n →
      ∃ B, let R := develop (track (rot n) u) B n
           RawCycle (FreeWord (ring n)) R ∧ SingleTrack n R ∧ R.length = F n :=
  fun u hu unit => optimal_at_unit hn hu unit univ.1 nonempty (univ.2 u hu)
end Gray06E

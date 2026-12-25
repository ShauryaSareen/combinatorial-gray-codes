import Orbit
namespace Gray06D
namespace Cyclic
variable {g : Action} {r : Nat → Nat → Nat} (A : Cyclic g r)
include A

/-- Choosing an arbitrary alignment preserves an orbit transversal. -/
theorem align_transversal {P T : List Nat}
    (nd : P.Nodup) (sub : ∀ x ∈ P, x ∈ representatives g (free g))
    (len : T.length = P.length) (validT : ∀ t ∈ T, t < g.period) :
    (aligned g P T).Nodup ∧
    (∀ x ∈ aligned g P T, ∃ y ∈ P, ∃ t < g.period, r t y = x) ∧
    (∀ y ∈ P, ∃ t < g.period, r t y ∈ aligned g P T) := by
  induction P generalizing T with
  | nil => simp [aligned]
  | cons p ps ih =>
    cases T with
    | nil => simp at len
    | cons t ts =>
      obtain ⟨hp,hps⟩ := List.nodup_cons.mp nd
      obtain ⟨ht,hts⟩ := List.forall_mem_cons.mp validT
      obtain ⟨hP,hPs⟩ := List.forall_mem_cons.mp sub
      obtain ⟨n,u,v⟩ := ih hps hPs (by simpa using len) hts
      have H := A.rep_iff.mp hP
      change (_ :: aligned g ps ts).Nodup ∧
        (∀ x ∈ _ :: aligned g ps ts, _) ∧ (∀ y ∈ p::ps, ∃ a < g.period, r a y ∈ _ :: aligned g ps ts)
      rw [A.agrees t p ht H.1.1]
      refine ⟨List.nodup_cons.mpr ⟨?_,n⟩,?_,?_⟩
      · intro h
        obtain ⟨y,hy,k,_,he⟩ := u _ h
        exact hp ((A.rep_eq (A.rep_iff.mp (hPs y hy)).2 H.2 he) ▸ hy)
      · intro x hx
        rcases List.mem_cons.mp hx with eq|mem
        · exact ⟨p,by simp,t,ht,eq.symm⟩
        · obtain ⟨y,hy,k,hk,he⟩ := u x mem
          exact ⟨y,List.mem_cons_of_mem _ hy,k,hk,he⟩
      · intro y hy
        rcases List.mem_cons.mp hy with eq|mem
        · subst y; exact ⟨t,ht,by simp⟩
        · obtain ⟨k,hk,hm⟩ := v y mem
          exact ⟨k,hk,List.mem_cons_of_mem _ hm⟩

theorem distinct_alignment {P T : List Nat}
    (nd : P.Nodup) (sub : ∀ x ∈ P, x ∈ representatives g (free g))
    (len : T.length = P.length) (validT : ∀ t ∈ T, t < g.period) :
    ∀ x ∈ aligned g P T, ∀ y ∈ aligned g P T, ∀ i j, r i x = r j y → x = y := by
  induction P generalizing T with
  | nil => simp [aligned]
  | cons p ps ih =>
    cases T with
    | nil => simp at len
    | cons t ts =>
      obtain ⟨hp,hps⟩ := List.nodup_cons.mp nd
      obtain ⟨ht,hts⟩ := List.forall_mem_cons.mp validT
      obtain ⟨hP,hPs⟩ := List.forall_mem_cons.mp sub
      have hlen : ts.length = ps.length := by simpa using len
      obtain ⟨_,u,_⟩ := A.align_transversal hps hPs hlen hts
      have H := A.rep_iff.mp hP
      have excl : ∀ x ∈ aligned g ps ts, ∀ i j, r i (r t p) ≠ r j x := by
        intro x hx i j eq
        obtain ⟨q,hq,k,_,rfl⟩ := u x hx
        rw [A.mul,A.mul] at eq
        have pq := A.rep_eq H.2 (A.rep_iff.mp (hPs _ hq)).2 eq
        exact hp (pq.symm ▸ hq)
      simp only [aligned,List.zipWith_cons_cons,A.agrees t p ht H.1.1]
      intro x hx y hy i j eq
      rcases List.mem_cons.mp hx with rfl|mx <;> rcases List.mem_cons.mp hy with rfl|my
      · rfl
      · exact False.elim (excl y my i j eq)
      · exact False.elim (excl x mx j i eq.symm)
      · exact ih hps hPs hlen hts x mx y my i j eq

/-- A generator-aligned tour of free representatives unfolds into a raw
Hamilton cycle on exactly the free words. -/
theorem transfer {P : List Nat} (perm : P.Perm (representatives g (free g)))
    (nonempty : P ≠ []) (lift : Lift g P 1) :
    ∃ B, B.length = P.length ∧ RawCycle (FreeWord g) (develop r B g.period) := by
  obtain ⟨T,len,ht,walk⟩ := lift
  let B := aligned g P T
  have lb : B.length = P.length := by simp [B,aligned,len]
  have nd : P.Nodup := perm.nodup_iff.mpr (List.nodup_range.sublist List.filter_sublist)
  obtain ⟨n,u,v⟩ := A.align_transversal nd (fun _ h => perm.mem_iff.mp h) len ht
  have pro : ∀ x ∈ B, FreeWord g x := by
    intro x hx
    obtain ⟨p,hp,t,_,rfl⟩ := u x hx
    exact A.invariant (A.rep_iff.mp (perm.mem_iff.mp hp)).1 _
  have disj : ∀ i < g.period, ∀ j < g.period, ∀ x ∈ B, ∀ y ∈ B,
      r i x = r j y → i = j ∧ x = y := by
    intro i hi j hj x hx y hy eq
    have xy := A.distinct_alignment nd (fun _ h => perm.mem_iff.mp h) len ht x hx y hy i j eq
    subst y
    exact ⟨A.free_disjoint (pro x hx) hi hj eq,rfl⟩
  have cov : ∀ x, FreeWord g x ↔ ∃ i < g.period, ∃ y ∈ B, r i y = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨p,hp,j,_,eq⟩ := A.exists_rep hx
      obtain ⟨t,_,hm⟩ := v p (perm.mem_iff.mpr hp)
      let k := (t+j)%g.period
      have hk : k < g.period := Nat.mod_lt _ A.pos
      have ee : r t p = r k x := by rw [← eq,A.mul,A.reduce (t+j)]
      exact ⟨(g.period-k)%g.period,Nat.mod_lt _ A.pos,_,hm,by
        rw [ee,← A.reduce,A.undo hk]⟩
    · rintro ⟨i,_,y,hy,rfl⟩
      exact A.invariant (pro y hy) i
  refine ⟨B,lb,?_⟩
  change Walk (B ++ [g.rotate (B.headD 0) 1]) at walk
  change B.Nodup at n
  cases e : B with
  | nil => rw [e] at lb; exact False.elim (nonempty (List.length_eq_zero_iff.mp lb.symm))
  | cons x xs =>
    rw [e] at pro walk n disj cov
    rw [List.headD_cons,A.agrees 1 x A.size (pro x (by simp)).1] at walk
    exact generator_lift A.pos A.edge (fun i => A.mul i 1 x)
      ((A.full x).trans (A.id x).symm) walk n disj cov
end Cyclic
end Gray06D

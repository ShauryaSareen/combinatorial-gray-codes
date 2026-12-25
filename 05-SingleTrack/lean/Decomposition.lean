import Components
namespace Gray06E
open Gray06D

/-- For offset u a quotient Hamilton cycle lifts to exactly gcd(u,period)
disjoint cycles. The development respects the actual chosen lift. -/
theorem decompose (A : Cyclic g r) {P : List Nat} {u : Nat} (hu : u < g.period)
    (perm : P.Perm (representatives g (free g))) (nonempty : P ≠ [])
    (lift : Lift g P u) :
    ∃ B, B.length = P.length ∧
    Partition (FreeWord g) (u.gcd g.period) ((g.period / u.gcd g.period)*P.length)
      (component r B u (g.period / u.gcd g.period)) := by
  obtain ⟨T,len,ht,walk⟩ := lift
  let B := aligned g P T
  have lb : B.length = P.length := by simp [B,aligned,len]
  have nd : P.Nodup := perm.nodup_iff.mpr (List.nodup_range.sublist List.filter_sublist)
  obtain ⟨n,U,v⟩ := A.align_transversal nd (fun _ h => perm.mem_iff.mp h) len ht
  have pro : ∀ x ∈ B, FreeWord g x := by
    intro x hx
    obtain ⟨p,hp,t,_,rfl⟩ := U x hx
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

  have ne : B ≠ [] := by
    intro e
    rw [e] at lb
    exact nonempty (List.length_eq_zero_iff.mp lb.symm)
  have head : B.headD 0 ∈ B := by cases e : B with
    | nil => contradiction
    | cons x xs => simp
  change Walk (B ++ [g.rotate (B.headD 0) u]) at walk
  rw [A.agrees u _ hu (pro _ head).1] at walk
  have hd := Nat.gcd_pos_of_pos_right u A.pos
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left u g.period)
  have tr : Walk (B ++ [r (u.gcd g.period * (u / u.gcd g.period)) (B.headD 0)]) := by
    rw [h1]; exact walk
  have res := partition_aux A hd (Nat.mul_div_cancel' (Nat.gcd_dvd_right u g.period)).symm
    (Nat.coprime_div_gcd_div_gcd hd) ne n tr disj cov
  rw [h1,lb] at res
  exact ⟨B,lb,res⟩

theorem ringDecomposition {n u : Nat} (hn : 1 < n) (hu : u < n) {P : List Nat}
    (perm : P.Perm (representatives (ring n) (free (ring n)))) (nonempty : P ≠ [])
    (lift : Lift (ring n) P u) :
    ∃ B, B.length = P.length ∧
    Partition (FreeWord (ring n)) (u.gcd n) ((n / u.gcd n)*P.length)
      (component (rot n) B u (n / u.gcd n)) :=
  decompose (cyclic_ring hn) hu perm nonempty lift
end Gray06E

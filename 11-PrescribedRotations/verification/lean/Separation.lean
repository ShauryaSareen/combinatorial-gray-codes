import Prime
namespace DD
/-! Composite P17. One-based positions in a small tile are reduced modulo d,
so zero denotes its editable last letter. -/
variable {d D : Nat}

/-- If the shift respects all edges except those incident with zero, the hole
can be filled. Run from the predecessor of zero backwards around its own cycle. -/
theorem fill_zero (hd : 0<d) (s : D%d ≠ 0) (f : W)
    (h : ∀ i, i%d ≠ 0 → (i+D)%d ≠ 0 → f (i%d) = f ((i+D)%d)) :
    ∃ g : W, Per g d ∧ Per g (D%d) ∧ ∀ i, i%d ≠ 0 → g i = f (i%d) := by
  let g : W := fun i => if i%d=0 then f (D%d) else f (i%d)
  have p : Per g d := by funext i; simp [R,g,Nat.add_mod_left]
  have edge : ∀ i, (i+D)%d ≠ 0 → g i = g (i+D) := by
    intro i u
    by_cases e : i%d=0
    · have w : (i+D)%d = D%d := by rw [←Nat.mod_add_mod,e,Nat.zero_add]
      simp [g,e,w,s]
    simp [g,e,u,h i e u]
  have aux : ∀ i, i%d ≠ 0 → (i+D)%d=0 → g i = f (D%d) := by
    intro i u c
    have chain : ∀ l, ((i+D)+l*D)%d≠0 →
        g (i+D+l*D) = f (D%d) := by
      intro l
      induction l with
      | zero => intro z; simp [c] at z
      | succ l ihl =>
        rw [Nat.succ_mul,←Nat.add_assoc]
        intro z
        rw [←edge _ z]
        by_cases w : (i+D+l*D)%d=0
        · simp [g,w]
        exact ihl w
    have w : (i+D+(d-1)*D)%d=i%d := by
      rw [Nat.add_assoc,Nat.add_comm D,←Nat.succ_mul,show (d-1).succ=d by omega,
        Nat.mul_comm d,Nat.add_mul_mod_self_right]
    have B := chain (d-1) (by rw [w];exact u)
    simpa [g,w,u] using B
  refine ⟨g,p,?_,fun i h => by simp [g,h]⟩
  unfold Per
  rw [p.red]
  funext i
  rw [R,Nat.add_comm]
  by_cases u : (i+D)%d=0
  · have t : i%d≠0 := by
      intro v; rw [←Nat.mod_add_mod,v,Nat.zero_add] at u;exact s u
    rw [aux i t u,show g (i+D) = f (D%d) by simp [g,u]]
  exact (edge _ u).symm

/-- The two last-bit variants are both primitive, expressed without a
distinguished value at residue zero. -/
def BothPrimitive (d : Nat) (f : W) :=
  ∀ g : W, Per g d → (∀ i, i%d ≠ 0 → g i = f (i%d)) →
    ∀ t, 0<t → t<d → ¬Per g t

/-- The actual comparison in blocks two and three forces divisibility.
The smaller template is required only on their common length D-1. -/
theorem forces_divisor (hd : 0<d) (lt : d<D) (f w : W) (hp : BothPrimitive d f)
    (small : ∀ j, D<j → j<3*D → j%d ≠ 0 → w j = f (j%d))
    (large : ∀ j, D<j → j<2*D → w j = w (j+D)) : d ∣ D := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro s
  have step : ∀ i, i%d ≠ 0 → (i+D)%d ≠ 0 → f (i%d) = f ((i+D)%d) := by
    intro i a b
    let M := D+1
    let j := M + ((i+(d-1)*M)%d)
    have u : j%d = i%d := by
      dsimp [j]
      rw [Nat.add_mod_mod,Nat.add_comm M,Nat.add_assoc,←Nat.succ_mul,
        show (d-1).succ=d by omega,Nat.mul_comm d,Nat.add_mul_mod_self_right]
    have v : (j+D)%d=(i+D)%d := by rw [←Nat.mod_add_mod,u,Nat.mod_add_mod]
    have h : D<j ∧ j<2*D := by
      have := Nat.mod_lt (i+(d-1)*M) hd
      dsimp [j,M] at *;omega
    have e := large j h.1 h.2
    rw [small j h.1 (by omega) (by rwa [u]), small (j+D) (by omega) (by omega)
      (by rwa [v]),u,v] at e
    exact e
  obtain ⟨g,p,q,a⟩ := fill_zero hd s f step
  exact hp g p a _ (by omega) (Nat.mod_lt _ hd) q

/-- Divisible case. The bits index A (false) or B (true) in the small
blocks, counted from zero. A possible last A lies outside the tested range. -/
theorem mixedImpossible {q : Nat} (b : W)
    (sorted : ∀ i j, q≤i → i≤j → j≤2*q → b i=true → b j=true)
    (mixed : ∃ i j, q≤i ∧ i<2*q ∧ q≤j ∧ j<2*q ∧ b i≠b j)
    (repeatFirst : b q=b (2*q)) : False := by
  obtain ⟨i,j,a,c,e,f,x⟩ := mixed
  have v : b (2*q)=true := by
    cases h : b i
    · exact sorted j _ e (by omega) (by omega) (by cases k : b j <;> simp_all)
    exact sorted i _ a (by omega) (by omega) h
  have u := repeatFirst.trans v
  exact x ((sorted q i (by omega) a (by omega) u).trans (sorted q j (by omega) e (by omega) u).symm)
end DD

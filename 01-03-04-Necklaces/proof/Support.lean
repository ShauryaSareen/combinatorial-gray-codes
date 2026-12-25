import Aligned
namespace DD
variable {x y z w : W} {d n k m : Nat}

/- A canonical word in the terminal interval H J ... J to J^m
has only H and J blocks. x=H, y=J, z=left endpoint, w=word. -/
set_option maxHeartbeats 1200000 in
theorem terminalSupport (a : OriginalNext ((k+1)*m) x y)
    (_px : Per x (k+1)) (py : Per y (k+1))
    (pre : EqP x y k) (o : P x (k+1)=true) (e : P y (k+1)=false)
    (_size : 0<m) (init : EqP z x (k+1))
    (endz : EqP (R z (k+1)) y ((k+1)*(m-1)))
    (bw : Big w) (pw : Per w ((k+1)*m)) (lo : y ≼ w) (hi : w ≼ z) :
    ∀ j, j<m → EqP (R w ((k+1)*j)) x (k+1) ∨ EqP (R w ((k+1)*j)) y (k+1) := by
  let d := k+1
  change ∀ j, j<m → EqP (R w (d*j)) x d ∨ EqP (R w (d*j)) y d
  by_cases h : y=w
  · intro j _
    right
    rw [←h,show R y (d*j)=y from py.extend (Nat.dvd_mul_right d j)]
    exact erefl _ _
  have g : x ≼ w := fun h' => a.gap w pw bw (lo.strict h) h'
  have E := (interval g hi init.sym).sym
  have top : ∀ j, value (R w (d*j)) d ≤ value x d := by
    intro j; rw [←E.value_eq];exact maxVal bw _ _
  have step : ∀ j, j<m → EqP (R w (d*j)) x d →
      value y (d*(m-(j+1))) ≤ value (R w (d*(j+1))) (d*(m-(j+1))) := by
    intro j l eq
    have T := (eq.tr init.sym).rev (eq.par.trans o) ((bw (d*j)).tr hi)
    rw [rr,←Nat.mul_succ] at T
    have t := endz.sub (show d*(m-(j+1))≤d*(m-1) from Nat.mul_le_mul_left d (by omega))
    rw [← t.value_eq]
    by_cases s : R z d = R w (d*(j+1))
    · rw [s];exact Nat.le_refl _
    exact aheadVal (T.strict s) _
  have bound : ∀ j, j<m → 0<j →
      value y (d*(m-j)) ≤ value (R w (d*j)) (d*(m-j)) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro l _
      by_cases f : j=0
      · apply step j (by omega)
        rwa [f,Nat.mul_zero,r0]
      have U := ih (by omega) (by omega)
      rw [show d*(m-j)=d+d*(m-(j+1)) by
        rw [show m-j=m-(j+1)+1 by omega,Nat.mul_succ,Nat.add_comm]] at U
      have L := truncVal U (Nat.le_add_right _ _)
      by_cases q : value y d = value (R w (d*j)) d
      · have A := valueSplit (sameVal q) (d*(m-(j+1)))
        have B := A.mp U
        rw [rr,←Nat.mul_succ,show R y d=y from py,show P y d=false from e] at B
        simpa using B
      have C : value x d = value y d+1 := by
        unfold d;rw [value,value,pre.value_eq,o,e];simp
      have := top j
      apply step j (by omega)
      exact sameVal (by omega)
  intro j jl
  by_cases f : j=0
  · left; rwa [f,Nat.mul_zero,r0]
  have C : value x d = value y d+1 := by
    unfold d;rw [value,value,pre.value_eq,o,e];simp
  have L := truncVal (bound j jl (by omega)) (show d≤d*(m-j) by
    simpa using Nat.mul_le_mul_left d (show 1≤m-j by omega))
  have := top j
  by_cases q : value y d = value (R w (d*j)) d
  · exact Or.inr (sameVal q.symm)
  exact Or.inl (sameVal (by omega))
end DD

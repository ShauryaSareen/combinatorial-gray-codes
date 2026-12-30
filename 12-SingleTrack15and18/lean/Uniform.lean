import Bounds
/-!
The quotient count at step 7281 = 9 × 809.  Two possible head residues
give a recurrence with nonnegative coefficients.  Deficits and excesses
would have to alternate around an odd cycle.  No field theory is needed.
-/
namespace Uniform
open Net
set_option maxHeartbeats 2500000

theorem congr_sum {f g : Nat → Nat} {n : Nat} (h : ∀ i, i<n → f i=g i) :
    sum f n=sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem periodic {g : Nat → Nat} {k : Nat} (per : ∀ t, g (t+k)=g t) (t u : Nat)
    (h : t%k=u%k) : g t=g u := by
  have aux (x m : Nat) : g (x+k*m)=g x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ←Nat.add_assoc, per, ih]
  have red (x : Nat) : g (x%k)=g x := by
    rw [←aux (x%k) (x/k),Nat.mod_add_div]
  exact (red t).symm.trans ((congrArg g h).trans (red u))

theorem exact_of_sum {f : Nat → Nat} {n k i : Nat} (hi : i<n)
    (h : sum f n=n*k) (mon : (∀ j, j<n → f j≤k) ∨ (∀ j, j<n → k≤f j)) :
    f i=k := by
  have bound {L : Nat → Nat} {m : Nat} (le : ∀ j, j<m → L j≤k) :
      sum L m ≤ m*k := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,Nat.succ_mul]
      exact Nat.add_le_add (ih (fun j hj => le j (by omega))) (le m (by omega))
  have bound' {L : Nat → Nat} {m : Nat} (ge : ∀ j, j<m → k≤L j) :
      m*k ≤ sum L m := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,Nat.succ_mul]
      exact Nat.add_le_add (ih (fun j hj => ge j (by omega))) (ge m (by omega))
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,Nat.succ_mul] at h
    have y : sum f n=n*k ∧ f n=k := by
      rcases mon with low|high
      · have := bound (L:=f) (m:=n) (fun j hj => low j (by omega))
        have := low n (by omega)
        omega
      · have := bound' (L:=f) (m:=n) (fun j hj => high j (by omega))
        have := high n (by omega)
        omega
    by_cases e : i=n
    · exact e.symm ▸ y.2
    · apply ih (by omega) y.1
      exact mon.imp (fun p j hj => p j (by omega)) (fun p j hj => p j (by omega))

/-- If a periodic two-point averaging relation is constant and one point
has strictly positive weight, any departure propagates a strict reversal.
Nine applications are already contradictory. -/
theorem recurrence {g : Nat → Nat} {k q n c d : Nat} {a : Nat → Nat}
    (per : ∀ t, g (t+9*q)=g t) (hn : 0<n)
    (classes : ∀ i, i<n → a i=c ∨ a i=d)
    (av : ∀ t, sum (fun i => g (t+q*a i)) n=n*k) (t : Nat) :
    g t=k := by
  let h := a 0
  let w := if h=c then d else c
  have two (j : Nat) (hj : j<n) : a j=h ∨ a j=w := by
    have A : h=c ∨ h=d := classes 0 hn
    have B := classes j hj
    unfold w; split <;> omega
  let D := 8*(q*h) + q*w
  have alt (u : Nat) : (g u<k → k<g (u+D)) ∧ (k<g u → g (u+D)<k) := by
    let s := u + 8*(q*h)
    have sh : g (s+q*h)=g u := by
      apply periodic per
      unfold s
      rw [show u+8*(q*h)+q*h=u+(9*q)*h by rw [Nat.mul_assoc 9 q h]; omega,
          Nat.add_mul_mod_self_left]
    have sw : s+q*w=u+D := by unfold D s; omega
    constructor
    · intro lo
      apply Classical.byContradiction; intro bad
      have r := exact_of_sum hn (av s) (.inl (by
        intro i hi
        rcases two i hi with e|e
        · rw [e,sh]; omega
        · rw [e,sw]; omega))
      change g (s+q*h)=k at r
      omega
    · intro hi
      apply Classical.byContradiction; intro bad
      have r := exact_of_sum hn (av s) (.inr (by
        intro i hj
        rcases two i hj with e|e
        · rw [e,sh]; omega
        · rw [e,sw]; omega))
      change g (s+q*h)=k at r
      omega
  have last : g (t+9*D)=g t := by
    apply periodic per
    rw [show D=q*(8*h+w) by unfold D; rw [Nat.mul_add,Nat.mul_left_comm q 8 h],
        ←Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have twice (u : Nat) : (g u<k → g (u+2*D)<k) ∧ (k<g u → k<g (u+2*D)) := by
    rw [show u+2*D=u+D+D by omega]
    exact ⟨(alt (u+D)).2 ∘ (alt u).1,(alt (u+D)).1 ∘ (alt u).2⟩
  let A := t+2*D
  let B := A+2*D
  let C := B+2*D
  let E := C+2*D
  have e := alt E
  rw [show E+D=t+9*D by unfold E C B A; omega,last] at e
  rcases Nat.lt_trichotomy (g t) k with u|u|u
  · have z := e.1 ((twice C).1 ((twice B).1 ((twice A).1 ((twice t).1 u))))
    omega
  · exact u
  · have z := e.2 ((twice C).2 ((twice B).2 ((twice A).2 ((twice t).2 u))))
    omega

theorem count {a : Nat → Nat} {b : Nat → Bool} {c d : Nat}
    (per : ∀ t, b (t+262116)=b t)
    (til809 : ∀ t, Net.sum (fun i => (b (t+809*a i)).toNat) 18 = 1)
    (classes : ∀ i, i<18 → a i%9 = c ∨ a i%9 = d)
    (t : Nat) : Net.sum (fun k => (b (t+7281*k)).toNat) 36 = 2 := by
  let g := fun u => sum (fun k => (b (u+7281*k)).toNat) 36
  have shift (u) : g (u+9*809)=g u := by
    have r := translate (fun k => (b (u+7281*k)).toNat) 36
    simp only [Nat.mul_zero,Nat.add_zero,show 7281*36=262116 by decide,per,
      show ∀ k, u+7281*(k+1)=u+9*809+7281*k by intro k; omega] at r
    exact Nat.add_right_cancel r
  apply recurrence (a:=fun i => a i%9) shift (by decide : 0<18) classes _ t
  intro u
  have s := swap (fun k i => (b (u+7281*k+809*a i)).toNat) 36 18
  rw [total (k:=1) (fun i _ => til809 (u+7281*i))] at s
  refine Eq.trans (congr_sum ?_) s.symm
  intro i _
  have eq := periodic shift (u+809*(a i%9)) (u+809*a i) (by omega)
  exact eq.trans (congr_sum (fun k _ => by rw [show u+809*a i+7281*k=u+7281*k+809*a i by omega]))

end Uniform
#check @Uniform.count
#print axioms Uniform.count

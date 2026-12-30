import Powers
import Reflection
namespace DD
variable {x y z w : W} {d n k j i t : Nat}

/-- Even primitive canonical words also have primitive last-bit partners at odd length. -/
theorem evenPartner (r : Root x (k+1)) (b : Big x) (e : P x (k+1)=false)
    (odd : (k+1)%2=1) : Root (flip x (k+1) k) (k+1) := by
  let y := flip x (k+1) k
  have py : Per y (k+1) := loopPer _ _
  have pre : EqP x y k := flipP _ (by omega)
  have ne : x k ≠ y k := by simp [y,flipAt _ (show k<k+1 by omega)]
  have o := First.odd (x:=x) (y:=y) (i:=k) ⟨pre,ne,e⟩
  have big := toggleBig r b py pre ne
  have a : OriginalNext (k+1) y x :=
    ⟨by omega,py,r.2.1,big,b,⟨k,pre,ne,e⟩,fun _ _ bz => powerGap py r.2.1 pre.sym o e bz⟩
  obtain ⟨p,s⟩ := py.root (by omega)
  obtain ⟨l,hl⟩ := s.dvd py
  have ol : l%2=1 := by rw [hl,Nat.mul_mod] at odd;cases Nat.mod_two_eq_zero_or_one l <;> simp_all
  have op : P y p=true := by
    rw [hl,show l=2*(l/2)+1 by omega,oddRepeat s.2.1] at o
    exact o
  have h := s.1
  cases p with
  | zero => omega
  | succ i =>
    have eq := a.uniqueRight (powerJump s big op ⟨l,hl⟩ a.pos)
    have px : Per x (i+1) := by rw [eq];exact loopPer _ _
    have lo := r.2.2 _ h px
    have hi := s.2.2 _ a.pos py
    change Root y (k+1)
    rwa [show k+1=i+1 by omega]

theorem strictRotation (r : Root x d) (b : Big x) (l : 0<i) (u : i<d) :
    value (R x i) d < value x d := by
  apply Nat.lt_of_le_of_ne (maxVal b _ _)
  intro eq
  exact Nat.not_le_of_lt u (r.2.2 _ l ((sameVal eq).all (r.2.1.rot _) r.2.1 r.1))

/-- At the B|C seam only a nontrivial rotation of the toggled last
primitive copy of C can appear in the leading e positions. -/
theorem lowPartner (r : Root x (k+1)) (b : Big x) (e : P x (k+1)=false)
    (odd : (k+1)%2=1) (l : 0<i) (u : i<k+1) :
    value (R (flip x (k+1) k) i) (k+1) < value x (k+1) := by
  let y := flip x (k+1) k
  have py : Per y (k+1) := loopPer _ _
  have pre : EqP x y k := flipP _ (by omega)
  have ne : x k ≠ y k := by simp [y,flipAt _ (show k<k+1 by omega)]
  have ry : Root y (k+1) := evenPartner r b e odd
  have o := First.odd (x:=x) (y:=y) (i:=k) ⟨pre,ne,e⟩
  have t := strictRotation ry (toggleBig r b py pre ne) l u
  have diff : value y (k+1) = value x (k+1)+1 := by
    rw [value,value,pre.value_eq,o,e];simp
  change value (R y i) (k+1) < _
  apply Nat.lt_of_le_of_ne (by omega)
  intro eq
  have f := (sameVal eq).par
  have H := pa y i (k+1)
  rw [f,e,Nat.add_comm,pa,show R y (k+1)=y from py,o] at H
  cases P y i <;> simp_all

/-- The predecessor edit is in the last primitive copy. Otherwise moving
the edit later by one period would improve the canonical representative. -/
theorem lateEdit (h : OriginalNext d x y) (ex : Per x t) (tl : 0<t) (td : t≤d)
    (diff : x j ≠ y j) (jd : j<d) (same : ∀ i, i<d → i≠j → x i=y i) :
    d ≤ j+t := by
  apply Nat.le_of_not_lt
  intro small
  have z : EqP y x j := fun i u => (same _ (by omega) (by omega)).symm
  have F := first_of_le h.lt.le z diff.symm
  have E : EqP x (R y (d-t)) (j+1) := by
    intro a ha
    have cyc : x (d-t+a)=x a := by
      rw [←ex.atAdd (d-t+a),show t+(d-t+a)=d+a by omega,h.px.atAdd]
    rw [R,←cyc]
    by_cases c : d-t+a<d
    · apply same _ c
      omega
    rw [show d-t+a=d+(a-t) by omega,h.px.atAdd,h.py.atAdd]
    apply same <;> omega
  exact h.by' _ ⟨j,F.move (erefl _ _) E⟩

theorem specialCut (pu : Per x (k+1+d)) (pv : Per y (k+1+d)) (bu : Big x) (bv : Big y)
    (pre : EqP x y k) (au : P x (k+1)=true) (av : P y (k+1)=false)
    (tail : EqP (R x (k+1)) (R y (k+1)) d)
    (top : ∀ l, 0<l → l≤d → P (R x (k+1)) l=true) :
    OriginalNext (k+1+d) x y := by
  apply cutCriterion k d pu pv bu bv pre au av tail
  intro w _ _ _
  have t : ∀ l, l≤d → value (R x (k+1)) l + 1 = 2^l := by
    intro l
    induction l with
    | zero => simp [value]
    | succ l ih =>
      intro ld
      rw [value,top _ (by omega) ld,Nat.pow_succ, ←ih (by omega)]
      simp; omega
  have := value_bound (R w (k+1)) d
  have := t d (by omega)
  omega
end DD

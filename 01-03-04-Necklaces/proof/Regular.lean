import Seam
namespace DD
variable {x y z w u v : W} {d n k j i t m : Nat}

theorem window (p : Per x d) (_hi : i<d)
    (left : ∀ a, i≤a → a<d → w a=x a) (right : EqP (R w d) x i) :
    EqP (R w i) (R x i) d := by
  intro a ha
  simp only [R]
  by_cases h : i+a<d
  · exact left _ (by omega) h
  rw [show i+a=d+(i+a-d) by omega,p.atAdd]
  exact right _ (by omega)

theorem windowLt (p : Per x d) (_hi : i<d) (left : EqP w x d)
    (right : EqP (R w d) x i) (big : Big x) (lt : value x d < value y d) :
    value (R w i) d < value y d := by
  rw [(window p _hi (fun a _ ha => left a ha) right).value_eq]
  exact Nat.lt_of_le_of_lt (maxVal big _ _) lt

/-- At the seam B|C, the comparison can be shortened to the root of C. -/
theorem seamB (r : Root x (t+1)) (b : Big x) (e : P x (t+1)=false)
    (odd : (t+1)%2=1) (px : Per x (k+1)) (td : t≤k)
    (hi : i<k+1) (late : k<i+t) (left : ∀ a, i≤a → a<k → w a=x a)
    (last : w k ≠ x k) (right : EqP (R w (k+1)) x (k+1)) :
    value (R w i) (k+1) < value x (k+1) := by
  let j := i+t-k
  have hj : 0<j := by unfold j;omega
  have lj : j<t+1 := by unfold j;omega
  have cyc : ∀ a, x (k-t+a)=x a := by
    intro a
    rw [←r.2.1.atAdd (k-t+a),show t+1+(k-t+a)=k+1+a by omega,px.atAdd]
  have q := lowPartner r b e odd hj lj
  have f : EqP (R w i) (R (flip x (t+1) t) j) (t+1) := by
    intro a ha
    simp only [R]
    by_cases h : i+a<k
    · rw [left _ (by omega) h,flipEq x (by unfold j;omega) (by unfold j;omega),
        ←cyc (j+a),show k-t+(j+a)=i+a by unfold j;omega]
    by_cases g : i+a=k
    · rw [g,show j+a=t by unfold j;omega,flipAt _ (by omega)]
      rw [←cyc t,show k-t+t=k by omega]
      cases aa : w k <;> cases bb : x k <;> simp_all
    have f := loopPer (t+1) (fun a => if a=t then !x a else x a)
    have per : Per (flip x (t+1) t) (t+1) := f
    rw [show j+a=t+1+(i+a-(k+1)) by unfold j;omega,per.atAdd,flipEq _ (by omega) (by omega)]
    rw [show i+a=k+1+(i+a-(k+1)) by omega]
    rw [Nat.add_sub_cancel_left]; exact right (i+a-(k+1)) (by omega)
  apply Nat.lt_of_not_ge
  intro H
  have h := truncVal H (show t+1≤k+1 by omega)
  rw [f.value_eq] at h
  omega

theorem seamA (r : Root x (t+1)) (b : Big x) (px : Per x (k+1))
    (hi : i<k+1) (late : k<i+t) (left : ∀ a, i≤a → a<k+1 → w a=x a)
    (right : EqP (R w (k+1)) x (k+1)) :
    value (R w i) (k+1) < value x (k+1) := by
  rw [(window px hi left (right.sub (by omega))).value_eq]
  refine Nat.lt_of_le_of_ne (maxVal b _ _) ?_
  intro e
  have s : R x i=x := (sameVal e).all (px.rot _) px (by omega)
  have p : Per x (k+1-i) := by
    rw [Per,←s,rr,show i+(k+1-i)=k+1 by omega,px, s]
  have := r.2.2 _ (by omega) p
  omega

theorem compareTwo (a : EqP w x d) (b : P x d=false)
    (h : value u d < value x d ∨
      value u d = value x d ∧ value (R u d) d < value (R w d) d) :
    u ≼ w := by
  intro g
  have f : ∀ m, value w m ≤ value u m := by
    intro m
    obtain ⟨i,t⟩ := g
    exact truncVal (Nat.le_of_lt (t.rank_lt (show i<i+m+1 by omega))) (by omega)
  have V := f d
  rw [a.value_eq] at V
  rcases h with H|⟨E,H⟩
  · omega
  have q := valueSplit (a.tr (sameVal E.symm)) d
  rw [a.par,b] at q
  have := q.mp (f (d+d))
  simp at this;omega

/- Lemma 2, regular case. The following k+1 bit blocks may be chosen
independently from y and its last-bit partner. -/
set_option maxHeartbeats 2000000 in
theorem regularCanonical (h : OriginalNext (k+1) x y) (e : P x (k+1)=false)
    (ed : Edge x y (k+1)) (r : Root y (k+1)) (o : P y (k+1)=true)
    (odd : (k+1)%2=1) (size : 3≤m) (pw : Per w ((k+1)*m))
    (init : EqP w x (k+1)) (blocks : ∀ a, 0<a → a<m →
      EqP (R w ((k+1)*a)) y (k+1) ∨ EqP (R w ((k+1)*a)) (flip y (k+1) k) (k+1)) :
    Big w := by
  let z := flip y (k+1) k
  have py := h.py
  have yb := h.by'
  have pz : Per z (k+1) := loopPer _ _
  have yz : EqP y z k := flipP _ (by omega)
  have ne : y k ≠ z k := by simp [z,flipAt _ (show k<k+1 by omega)]
  have zb := toggleBig r yb pz yz ne
  have rz : Root z (k+1) := partnerPrimitive r yb o odd
  have yl := (rank_lt py h.px h.pos).mpr h.lt
  have zl : value z (k+1) < value x (k+1) :=
    Nat.lt_trans ((rank_lt pz py h.pos).mpr (powerJump r yb o (Nat.dvd_refl _) h.pos).lt) yl
  have common : ∀ a, 0<a → a<m → EqP (R w ((k+1)*a)) y k := by
    intro a l u
    rcases blocks a l u with f|f
    · exact f.sub (by omega)
    exact (f.sub (by omega)).tr yz.sym
  obtain ⟨j,jd,diff,same⟩ := ed
  have jk : j<k := by
    apply Nat.lt_of_not_ge
    intro g
    have H := first_of_le h.lt.le (show EqP y x j from fun a u => (same a (by omega) (by omega)).symm) diff.symm
    have := H.even
    rw [show j=k by omega,o] at this;contradiction
  have commonC : EqP x y j := fun a u => same a (by omega) (by omega)
  have sec : EqP (R w (k+1)) y (k+1) ∨ EqP (R w (k+1)) z (k+1) := by
    simpa [z] using blocks 1 (by omega) (by omega)
  have sc : EqP (R w (k+1)) y k := by simpa using common 1 (by omega) (by omega)
  intro s
  rw [←pw.red s]
  generalize hq : s%((k+1)*m)=q
  have H : q<(k+1)*m := hq ▸ Nat.mod_lt _ (Nat.mul_pos h.pos (by omega))
  let a := q/(k+1)
  let i := q%(k+1)
  have im : i<k+1 := Nat.mod_lt _ h.pos
  have am : a<m := (Nat.div_lt_iff_lt_mul h.pos).mpr (by rwa [Nat.mul_comm])
  have Q : q=(k+1)*a+i := by rw [Nat.add_comm];exact (Nat.mod_add_div _ _).symm
  rw [Q,←rr]
  by_cases ha : a=0
  · rw [ha,Nat.mul_zero,r0]
    by_cases g : i=0
    · rw [g,r0];exact irr _
    apply compareTwo init e
    by_cases l : i≤j
    · have f := window h.px im (fun t _ u => init t u) (((sc.sub (show j≤k by omega)).tr commonC.sym).sub l)
      rw [f.value_eq]
      rcases Nat.lt_or_eq_of_le (maxVal h.bx i (k+1)) with u|u
      · exact Or.inl u
      refine Or.inr ⟨u,?_⟩
      rw [rr,Nat.add_comm i,←rr]
      have third : EqP (R (R w (k+1)) (k+1)) y k := by
        rw [rr,←Nat.mul_two];exact common 2 (by omega) (by omega)
      rcases sec with S|S
      · rw [(window py im (fun t _ b => S t b) (third.sub (by omega))).value_eq,S.value_eq]
        exact strictRotation r yb (by omega) im
      · rw [(window pz im (fun t _ b => S t b) ((third.tr yz).sub (by omega))).value_eq,S.value_eq]
        exact strictRotation rz zb (by omega) im
    left
    rw [(window py im (fun t v u => (init t u).trans (same t u (by omega))) (sc.sub (by omega))).value_eq]
    exact Nat.lt_of_le_of_lt (maxVal yb _ _) yl
  apply compareTwo init e
  left
  let v := R w ((k+1)*a)
  have nxt : R v (k+1)=R w ((k+1)*(a+1)) := by unfold v; rw [rr,Nat.mul_succ]
  by_cases last : a+1=m
  · rw [last,show R w ((k+1)*m)=w from pw] at nxt
    have right : EqP (R v (k+1)) x (k+1) := by rwa [nxt]
    by_cases l : i≤j
    · have u := ((right.sub (show j≤k+1 by omega)).tr commonC).sub l
      rcases blocks a (by omega) am with f|f
      · exact windowLt py im f u yb yl
      exact windowLt pz im f (u.tr (yz.sub (by omega))) zb zl
    obtain ⟨t,rt⟩ := h.px.root h.pos
    have ht := rt.1
    cases t with
    | zero => omega
    | succ t =>
      have td := rt.2.2 _ h.pos h.px
      have late := lateEdit h rt.2.1 ht td diff jd same
      rcases blocks a (by omega) am with f|f
      · exact seamA rt h.bx h.px im (by omega)
          (fun b l u => (f b u).trans (same b u (by omega)).symm) right
      have ot : (t+1)%2=1 := by
        obtain ⟨c,ec⟩ := rt.dvd h.px
        rw [ec,Nat.mul_mod] at odd
        cases Nat.mod_two_eq_zero_or_one (t+1) <;> simp_all
      have et : P x (t+1)=false := by
        obtain ⟨c,ec⟩ := rt.dvd h.px
        have oc : c%2=1 := by
          rw [ec,Nat.mul_mod] at odd
          cases Nat.mod_two_eq_zero_or_one c <;> simp_all
        rw [ec,show c=2*(c/2)+1 by omega,oddRepeat rt.2.1] at e
        exact e
      apply seamB rt h.bx et ot h.px (by omega) im (by omega) _ _ right
      · intro b l u
        exact ((f b (by omega)).trans (yz b u).symm).trans (same b (by omega) (by omega)).symm
      · rw [show v k=z k from f k (by omega),same k (by omega) (by omega)]
        exact ne.symm
  have u : EqP (R v (k+1)) y i := by
    rw [nxt]; exact (common (a+1) (Nat.succ_pos a) (by omega)).sub (by omega)
  rcases blocks a (Nat.pos_of_ne_zero ha) am with f|f
  · exact windowLt py im f u yb yl
  exact windowLt pz im f (u.tr (yz.sub (by omega))) zb zl
end DD

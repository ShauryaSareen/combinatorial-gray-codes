import Auxiliary
namespace DD
variable {x y z : W} {i j k n : Nat}

/-- A primitive canonical word has no nonempty proper even border. -/
theorem borderOdd (a : Root x n) (b : Big x) (ij : i+j=n) (hi : 0<i)
    (hj : 0<j) (p : EqP (R x i) x j) : P x j=true := by
  cases e : P x j with
  | true => rfl
  | false =>
    have s := p.cancel (p.par.trans e) (b i)
    rw [rr,ij,show R x n = x from a.2.1] at s
    have := a.2.2 _ hj ((b j).antisym s)
    omega

theorem togglePrefix (a : Root x (k+1)) (b : Big x) 
    (common : EqP x y k) (ne : x k ≠ y k) (ij : i+j=k) (hi : 0<i) :
    value x (j+1) ≤ value (R y i) (j+1) →
    P x (j+1)=true ∧ value (R y i) (j+1) = value x (j+1) := by
  have h : EqP (R x i) (R y i) j := common.tail (by omega)
  have u := maxVal b i (j+1)
  have diff : P (R x i) (j+1) ≠ P (R y i) (j+1) := by
    rw [P,P,h.par]
    simp only [R,ij]
    cases P (fun t => y (i+t)) j <;> cases hx : x k <;> cases hy : y k <;> simp_all
  intro v
  have D : P x (j+1)=false → value (R x i) (j+1) ≠ value x (j+1) := by
    intro e eq
    have z := borderOdd a b (i:=i) (j:=j+1) (by omega) hi (by omega) (sameVal eq)
    simp [e] at z
  rw [value,value,h.value_eq] at u
  rw [value,value] at v
  rw [value,value,h.value_eq] at D
  rw [value,value]
  cases l : P x (j+1) <;> cases r : P (R x i) (j+1) <;>
    cases s : P (R y i) (j+1) <;> simp [l,r,s] at * <;> omega

theorem toggleBig (a : Root x (k+1)) (b : Big x) (q : Per y (k+1))
    (common : EqP x y k) (ne : x k ≠ y k) : Big y := by
  intro s
  rw [← q.red s]
  generalize hm : s%(k+1)=i
  have hi : i<k+1 := hm ▸ Nat.mod_lt _ (by omega)
  by_cases h : i=0
  · rw [h,r0];exact irr _
  let j := k-i
  have ij : i+j=k := by unfold j;omega
  intro t
  have larger := (rank_lt q (q.rot i) (by omega)).mpr t
  have f : EqP x y (j+1) := common.sub (by omega)
  have v := truncVal (Nat.le_of_lt larger) (show j+1≤k+1 by omega)
  rw [←f.value_eq] at v
  obtain ⟨odd,E⟩ := togglePrefix a b common ne ij (by omega) v
  have T := valueSplit ((sameVal E).tr f) i
  rw [show j+1+i=k+1 by omega,rr,show i+(j+1)=k+1 by omega,
    show R y (k+1)=y from q,(sameVal E).par,odd] at T
  simp at T
  apply Nat.not_le_of_lt larger
  apply T.mpr
  rw [←(common.sub (show i≤k by omega)).value_eq]
  apply Nat.le_of_not_lt
  intro lt
  cases i with
  | zero => contradiction
  | succ i =>
    have := togglePrefix a b common ne (i:=j+1) (j:=i) (by omega) (by omega) (Nat.le_of_lt lt)
    omega

theorem Per.extend (h : Per x k) (dv : k ∣ n) : Per x n := by
  rw [Per, ← h.red n, Nat.mod_eq_zero_of_dvd dv,r0]

/-- No canonical stream can come strictly between the two periodic words. -/
theorem powerGap (px : Per x (k+1)) (py : Per y (k+1))
    (pre : EqP x y k) (o : P x (k+1)=true) (e : P y (k+1)=false)
    (bz : Big z) (lo : y ≺ z) (hi : z ≺ x) : False := by
  have T := interval lo.le hi.le pre.sym
  by_cases h : y k=z k
  · have a := (T.ext h).cancel e lo.le
    rw [show R y (k+1)=y from py] at a
    have all : ∀ i, EqP y z i := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro j hj
        by_cases p : j<k+1
        · exact T.ext h j p
        let b := j-(k+1)
        have B := interval a (bz (k+1)) (ih (b+1) (by unfold b;omega))
        have u := B b (by omega)
        rw [R,show k+1+b=j by unfold b;omega] at u
        exact (py.bit j).symm.trans (by
          rw [show j%(k+1)=b%(k+1) by
            conv => lhs; lhs; rw [show j=k+1+b by unfold b;omega]
            rw [Nat.add_mod_left]]
          exact (py.bit b).trans u)
    obtain ⟨i,f⟩ := lo
    exact f.ne (all (i+1) i (by omega))
  have neq : x k ≠ y k := fun r => by rw [(pre.ext r).par,e] at o;contradiction
  have E : x k=z k := by
    cases a : x k <;> cases b : y k <;> cases c : z k <;> simp_all
  have X := (T.sym.tr pre.sym).ext E.symm
  have u := X.shrink (X.par.trans o) hi
  rw [show R x (k+1)=x from px] at u
  exact bz _ (hi.tr u)

theorem powerJump (a : Root x (k+1)) (b : Big x) (o : P x (k+1)=true)
    (d : k+1 ∣ n) (hn : 0<n) :
    OriginalNext n x (flip x (k+1) k) := by
  let y := flip x (k+1) k
  have py : Per y (k+1) := loopPer _ _
  have pre : EqP x y k := flipP _ (by omega)
  have ne : x k ≠ y k := by simp [y,flipAt _ (show k<k+1 by omega)]
  have e : P y (k+1)=false := by
    rw [P,←pre.par]
    rw [P] at o
    revert o ne
    cases P x k <;> cases x k <;> cases y k <;> decide
  exact ⟨hn,a.2.1.extend d,py.extend d,b,toggleBig a b py pre ne,
    ⟨k,pre.sym,ne.symm,e⟩,fun _ _ bz => powerGap a.2.1 py pre o e bz⟩

theorem OriginalNext.uniqueRight (a : OriginalNext n x y) (b : OriginalNext n x z) :
    y=z :=
  LeG.antisym (fun p => b.gap _ a.py a.by' p a.lt) (fun p => a.gap _ b.py b.by' p b.lt)

/-- Exact successor for every odd primitive root, including proper powers. -/
theorem successorClassification (a : OriginalNext n x y) (r : Root x (k+1)) :
    Edge x y n ∨ (k+1<n ∧ P x (k+1)=true ∧ y = flip x (k+1) k) := by
  have h := r.2.2 _ a.pos a.px
  by_cases e : k+1=n ∨ P x (k+1)=false
  · exact Or.inl (degni_drisko a r e)
  have o : P x (k+1)=true := by cases t : P x (k+1) <;> simp_all
  exact Or.inr ⟨by omega,o,a.uniqueRight (powerJump r a.bx o (r.dvd a.px) a.pos)⟩

theorem oddRepeat (p : Per x n) (j : Nat) :
    P x (n*(2*j+1)) = P x n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n*(2*(j+1)+1)=n+(n+n*(2*j+1)) by
      rw [Nat.mul_add 2 j 1,Nat.mul_add n,Nat.mul_add n (2*j) 2,Nat.mul_two,
          Nat.mul_add n (2*j) 1];omega,pa,show R x n=x from p,pa x n,show R x n=x from p,ih]
    cases P x n <;> rfl

theorem partnerPrimitive (r : Root x (k+1)) (b : Big x) (o : P x (k+1)=true)
    (odd : (k+1)%2=1) : Root (flip x (k+1) k) (k+1) := by
  let y := flip x (k+1) k
  have a : OriginalNext (k+1) x y := powerJump r b o (Nat.dvd_refl _) (by omega)
  have e : P y (k+1)=false := by
    have pre : EqP x y k := flipP _ (by omega)
    have ne : x k ≠ y k := by simp [y,flipAt _ (show k<k+1 by omega)]
    rw [P,←pre.par]
    rw [P] at o
    revert o ne
    cases P x k <;> cases x k <;> cases y k <;> decide
  obtain ⟨p,s⟩ := a.py.root a.pos
  have d := s.dvd a.py
  obtain ⟨j,hj⟩ := d
  have oj : j%2=1 := by rw [hj,Nat.mul_mod] at odd;cases Nat.mod_two_eq_zero_or_one j <;> simp_all
  have ey : P y p=false := by
    rw [hj,show j=2*(j/2)+1 by omega,oddRepeat s.2.1] at e
    exact e
  have h := s.1
  cases p with
  | zero => omega
  | succ i =>
    let z := flip y (i+1) i
    have pz : Per z (i+1) := loopPer _ _
    have pre : EqP y z i := flipP _ (by omega)
    have ne : y i ≠ z i := by simp [z,flipAt _ (show i<i+1 by omega)]
    have oz : P z (i+1)=true := First.odd (x:=y) ⟨pre,ne,ey⟩
    have bz := toggleBig s a.by' pz pre ne
    have q : OriginalNext (k+1) z y :=
      ⟨a.pos,pz.extend ⟨j,hj⟩,a.py,bz,a.by',⟨i,pre,ne,ey⟩,
       fun _ _ bw => powerGap pz s.2.1 pre.sym oz ey bw⟩
    have same : x=z := LeG.antisym
      (fun t => a.gap _ q.px q.bx q.lt t) (fun t => q.gap _ a.px a.bx a.lt t)
    have lo := r.2.2 _ h (by rw [same];exact pz)
    have hi := s.2.2 _ a.pos a.py
    change Root y (k+1)
    rwa [show k+1=i+1 by omega]
end DD

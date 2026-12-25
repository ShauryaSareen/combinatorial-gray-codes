import Initial
namespace DD
namespace Blocks
variable {x y z u v : W} {d n m a b i t k : Nat}

def word (d m : Nat) (f : Nat → W) : W :=
  loop (d*m) (fun j => f (j/d) (j%d))
theorem periodic (f : Nat → W) : Per (word d m f) (d*m) := loopPer _ _

variable {f g : Nat → W}
theorem cell (f : Nat → W) (p : 0<d) (u : i<m) :
    EqP (R (word d m f) (d*i)) (f i) d := by
  intro j hj
  have h := Nat.mul_le_mul_left d u
  rw [Nat.mul_succ] at h
  simp [R,word,loop,Nat.mod_eq_of_lt (show d*i+j<d*m by omega),Nat.mul_add_div p,
        Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]

theorem agree (p : 0<d) (l : i≤m) (e : ∀ a, a<i → EqP (f a) (g a) d) :
    EqP (word d m f) (word d m g) (d*i) := by
  intro j hj
  have H := Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ l)
  simp only [word,loop,Nat.mod_eq_of_lt H]
  exact e _ ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm])) _ (Nat.mod_lt _ p)

theorem before (p : 0<d) (l : i<m) (q : EqP (f i) (g i) t) (td : t≤d)
    (e : ∀ a, a<i → EqP (f a) (g a) d) :
    EqP (word d m f) (word d m g) (d*i+t) := by
  intro j hj
  by_cases r : j<d*i
  · exact agree p (Nat.le_of_lt l) e _ r
  have z := ((cell f p l).sub td).tr (q.tr ((cell g p l).sub td).sym)
  simpa only [R,Nat.add_sub_of_le (Nat.le_of_not_lt r)] using z (j-d*i) (by omega)

theorem diff (p : 0<d) (l : i<m) (e : Edge (f i) (g i) d)
    (same : ∀ a, a<m → a≠i → EqP (f a) (g a) d) :
    Edge (word d m f) (word d m g) (d*m) := by
  obtain ⟨j,hj,ne,S⟩ := e
  have h := Nat.mul_le_mul_left d l
  rw [Nat.mul_succ] at h
  refine ⟨d*i+j,by omega,fun t => ne (((cell f p l) _ hj).symm.trans
       (t.trans (cell g p l _ hj))),?_⟩
  intro u hu g'
  simp only [word,loop,Nat.mod_eq_of_lt hu]
  by_cases a : u/d=i
  · rw [a];apply S _ (Nat.mod_lt _ p)
    intro c
    have t := Nat.mod_add_div u d
    rw [a,c] at t;omega
  exact same _ ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm])) a _ (Nat.mod_lt _ p)

theorem par (p : 0<d) (l : i<m) :
    P (word d m f) (d*(i+1)) = (P (word d m f) (d*i) ^^ P (f i) d) := by
  rw [Nat.mul_succ,pa,(cell _ p l).par]

theorem flipParity (e : Edge x y n) : P x n ≠ P y n := by
  obtain ⟨j,hj,ne,t⟩ := e
  induction n with
  | zero => omega
  | succ n ih =>
    rw [P,P]
    by_cases b : j=n
    · subst j
      have u : EqP x y n := fun i lt => t i (by omega) (by omega)
      rw [u.par]
      revert ne;cases P y n <;> cases x n <;> cases y n <;> decide
    have l := ih (by omega) (fun i h => t i (by omega))
    rw [t n (by omega) (by omega)]
    revert l;cases P x n <;> cases P y n <;> cases y n <;> decide

theorem rawNext (px : Per x (n+1)) (py : Per y (n+1)) (bx : Big x) (by' : Big y)
    (pre : EqP x y n) (o : P x (n+1)=true) (e : P y (n+1)=false) :
    OriginalNext (n+1) x y := by
  have ne : y n ≠ x n := fun a => by rw [(pre.ext a.symm).par,e] at o;contradiction
  exact ⟨by omega,px,py,bx,by',⟨n,pre.sym,ne,e⟩,fun _ _ bz => powerGap px py pre o e bz⟩

theorem topRank (s : ∀ i, 0<i → i≤n → P x i=true) : value x n+1=2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value,s _ (by omega) (by omega),Nat.pow_succ,←ih (fun i a b => s i a (by omega))]
    simp;omega

theorem prior (px : Per x n) (b : Big x) (o : P x n=true) (hn : 0<n) (odd : n%2=1) :
    (∀ i, 0<i → i≤n → P x i=true) ∨
    ∃ c, OriginalNext n c x ∧ Edge c x n ∧ P c n=false := by
  by_cases h : ∃ y, Per y n ∧ Big y ∧ x ≺ y
  · obtain ⟨y,py,by',l⟩ := h
    have sel : ∃ c, OriginalNext n c x := by
      generalize eq : value y n=t
      induction t using Nat.strongRecOn generalizing y with
      | ind t ih =>
        by_cases a : ∀ z, Per z n → Big z → x ≺ z → z ≺ y → False
        · exact ⟨y,hn,py,px,by',b,l,a⟩
        apply Classical.byContradiction
        intro q
        exact a (fun z pz bz u v => q (ih (value z n) (by rw [←eq];exact (rank_lt pz py hn).mpr v) z pz bz u rfl))
    obtain ⟨c,hc⟩ := sel
    obtain ⟨d,r⟩ := hc.px.root hn
    have dp := r.1
    cases d with
    | zero => omega
    | succ d =>
      rcases successorClassification hc r with e|⟨_,a,t⟩
      · have f := flipParity e
        right;refine ⟨c,hc,e,?_⟩;cases g : P c n <;> simp_all
      have p : Per x (d+1) := by rw [t];exact loopPer _ _
      have pre : EqP c x d := by rw [t];exact flipP _ (by omega)
      have ne : x d ≠ c d := by rw [t];simp [flipAt _ (show d<d+1 by omega)]
      have even := (first_of_le hc.lt.le pre.sym ne).even
      obtain ⟨j,hj⟩ := r.dvd hc.px
      have oj : j%2=1 := by rw [hj,Nat.mul_mod] at odd;cases Nat.mod_two_eq_zero_or_one j <;> simp_all
      rw [hj,show j=2*(j/2)+1 by omega,oddRepeat p,even] at o
      contradiction
  left
  let y := loop n (fun i => decide (i=0))
  have py : Per y n := loopPer _ _
  have top : ∀ i, 0<i → i≤n → P y i=true := by
    intro i u v
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp [P,y,loop]
      | succ i =>
        rw [P,ih (by omega) (by omega)]
        simp [y,loop,Nat.mod_eq_of_lt (show i+1<n by omega)]
  have hi := topRank top
  have by' : Big y := by
    intro i t
    have u := (rank_lt py (py.rot i) hn).mpr t
    have := value_bound (R y i) n
    omega
  have eq : value x n=value y n := by
    have u : value y n ≤ value x n := Nat.le_of_not_lt (fun l =>
      h ⟨y,py,by',(rank_lt px py hn).mp l⟩)
    have := value_bound x n;omega
  intro i a c
  rw [((sameVal eq).sub c).par,top i a c]
end Blocks
end DD

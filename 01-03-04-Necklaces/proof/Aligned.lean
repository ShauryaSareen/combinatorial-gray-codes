import Regular
namespace DD
variable {x y z w u v : W} {d n k j i t m : Nat}

theorem aheadVal (a : x ≺ y) (d : Nat) : value x d ≤ value y d := by
  obtain ⟨i,t⟩ := a
  exact truncVal (Nat.le_of_lt (t.rank_lt (show i<i+d+1 by omega))) (by omega)

/-- With an odd first block, a rival with the same first block must
have a second block no greater in forward rank. -/
theorem alignedTest (pos : 0<d) (size : 2≤m) (pw : Per w (d*m))
    (odd : P w d=true)
    (inside : ∀ a i, a<m → 0<i → i<d → value (R w (d*a+i)) d < value w d)
    (aligned : ∀ a, 0<a → a<m → value w d ≤ value (R w (d*a)) d →
      EqP w (R w (d*a)) d ∧ value (R w d) d < value (R w (d*(a+1))) d) :
    Big w := by
  intro s
  rw [←pw.red s]
  generalize hq : s%(d*m)=q
  have H : q<d*m := hq ▸ Nat.mod_lt _ (Nat.mul_pos pos (by omega))
  let a := q/d
  let i := q%d
  have im : i<d := Nat.mod_lt _ pos
  have am : a<m := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  have Q : q=d*a+i := by rw [Nat.add_comm];exact (Nat.mod_add_div _ _).symm
  rw [Q]
  intro g
  by_cases c : i=0
  · rw [c,Nat.add_zero] at g
    by_cases h : a=0
    · rw [h,Nat.mul_zero,r0] at g; exact irr _ g
    obtain ⟨p,v⟩ := aligned a (Nat.pos_of_ne_zero h) am (aheadVal g d)
    have G := aheadVal (p.shrink odd g) d
    rw [rr,← Nat.mul_succ] at G
    exact Nat.not_lt_of_ge G v
  exact Nat.not_lt_of_ge (aheadVal g d) (inside a i am (Nat.pos_of_ne_zero c) im)

theorem afterBlock (pw : Per w (d*m)) (h : a+1=m) : R w (d*(a+1))=w := by
  rw [h];exact pw

/-- Special auxiliary family. First block 100...0. All block heads are
one. The second block has lower forward rank than any other block. -/
theorem specialCanonical (pos : 0<d) (size : 3≤m) (pw : Per w (d*m))
    (top : ∀ l, 0<l → l≤d → P w l=true)
    (heads : ∀ a, a<m → w (d*a)=true)
    (low : ∀ a, a<m → a≠1 → value (R w d) d < value (R w (d*a)) d) :
    Big w := by
  have eq : ∀ l, l≤d → value w l+1=2^l := by
    intro l
    induction l with
    | zero => simp [value]
    | succ l ih =>
      intro t
      rw [value,top _ (by omega) t,Nat.pow_succ, ←ih (by omega)]
      simp;omega
  have topeq : ∀ v, value w d ≤ value v d → EqP w v d := by
    intro v u
    have := value_bound v d
    have := eq d (by omega)
    exact sameVal (by omega)
  apply alignedTest pos (by omega : 2≤m) pw (top _ pos (by omega))
  · intro a i ha hi id
    apply Nat.lt_of_not_ge
    intro ge
    have E := topeq _ ge (d-i) (by omega)
    rw [R,show d*a+i+(d-i)=d*(a+1) by rw [Nat.mul_succ];omega] at E
    have g : w (d*(a+1))=true := by
      by_cases p : a+1=m
      · rw [p,← Nat.add_zero (d*m),pw.atAdd]
        simpa using heads 0 (by omega)
      exact heads _ (by omega)
    have f := top (d-i+1) (by omega) (by omega)
    rw [P,top _ (by omega) (by omega),E,g] at f
    contradiction
  intro a ha am ge
  refine ⟨topeq _ ge,?_⟩
  by_cases h : a+1=m
  · rw [afterBlock pw h]
    simpa using low 0 (by omega) (by omega)
  exact low _ (by omega) (by omega)

/-- A block sharing the first d-1 bits with the top block
strictly beats T and its toggle, whose penultimate bit is one. -/
theorem specialLow (a : ∀ l, 0<l → l≤k+1 → P x l=true)
    (b : P y (k+1)=false) : value y (k+2) < value x (k+2) := by
  have eq : ∀ l, l≤k+1 → value x l+1=2^l := by
    intro l
    induction l with
    | zero => simp [value]
    | succ l ih =>
      intro t
      rw [value,a _ (by omega) t,Nat.pow_succ, ←ih (by omega)]
      simp;omega
  have r := eq k (by omega)
  have g := value_bound y k
  apply Nat.lt_of_not_ge
  intro ge
  have h := truncVal ge (show k+1≤k+2 by omega)
  rw [value,value,a _ (by omega) (by omega),b] at h
  simp at h;omega

/-- Both terminal families AB...B and AB...BA. -/
theorem terminalCanonical (r : Root x (k+1)) (b : Big x) (o : P x (k+1)=true)
    (odd : (k+1)%2=1) (size : 3≤m) (pw : Per w ((k+1)*m))
    (init : EqP w x (k+1))
    (rest : ∀ a, 0<a → a<m → EqP (R w ((k+1)*a)) (flip x (k+1) k) (k+1)
      ∨ (a+1=m ∧ EqP (R w ((k+1)*a)) x (k+1))) : Big w := by
  let y := flip x (k+1) k
  have h : OriginalNext (k+1) x y := powerJump r b o (Nat.dvd_refl _) r.1
  have ly := (rank_lt h.py h.px h.pos).mpr h.lt
  have pre : EqP x y k := flipP _ (by omega)
  have blocks : ∀ a, a<m → EqP (R w ((k+1)*a)) x (k+1) ∨
      EqP (R w ((k+1)*a)) y (k+1) := by
    intro a u
    by_cases l : a=0
    · left;simpa [l] using init
    rcases rest a (Nat.pos_of_ne_zero l) u with f|f
    · exact Or.inr f
    exact Or.inl f.2
  apply alignedTest r.1 (by omega : 2≤m) pw (init.par.trans o)
  · intro a i ha hi id
    have sc : EqP (R (R w ((k+1)*a)) (k+1)) x k := by
      rw [rr,←Nat.mul_succ]
      by_cases l : a+1=m
      · rw [afterBlock pw l];exact init.sub (by omega)
      rcases blocks (a+1) (by omega) with f|f
      · exact f.sub (by omega)
      exact (f.sub (by omega)).tr pre.sym
    rw [←rr,init.value_eq]
    rcases blocks a ha with f|f
    · rw [(window h.px id (fun t _ u => f t u) (sc.sub (by omega))).value_eq]
      exact strictRotation r b hi id
    exact windowLt h.py id f ((sc.tr pre).sub (by omega)) h.by' ly
  intro a ha am ge
  rcases rest a ha am with f|⟨l,f⟩
  · rw [init.value_eq,f.value_eq] at ge
    exact False.elim (Nat.not_lt_of_ge ge ly)
  refine ⟨init.tr f.sym,?_⟩
  have second : EqP (R w (k+1)) y (k+1) := by
    rcases rest 1 (by omega) (by omega) with u|u
    · simpa using u
    omega
  rw [afterBlock pw l,init.value_eq,second.value_eq]
  exact ly
end DD

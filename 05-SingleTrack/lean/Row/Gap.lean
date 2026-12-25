import Row.Cuts
namespace DD
variable {x y z : W} {i j k n m r d : Nat}

theorem splitEven (sy : Small y) (e : EqP x y d) (v : x d ≠ y d)
    (l : 0<i) (b : i≤d) (w : EqP x (R x i) (d+1-i)) : P x (d+1-i)=false := by
  have t : EqP y (R y i) (d-i) := by
    exact (e.sym.sub (by omega)).tr ((w.sub (by omega)).tr (e.tail (by omega)))
  have h : y (d-i) ≠ R y i (d-i) := by
    rw [←e _ (by omega),w _ (by omega),R,R,Nat.add_sub_of_le b]
    exact v
  have g := (first_of_le (sy i) t h).even
  rw [show d-i+1=d+1-i by omega] at g
  exact (e.sub (show d+1-i≤d by omega)).par.trans g

theorem swapPrefix (dn : d<n) (e : EqP x y d) (v : x d ≠ y d) :
    EqP x (flip y n d) (d+1) := by
  apply (e.tr (flipP _ dn)).ext
  rw [flipAt y dn]; revert v; cases x d <;> cases y d <;> decide

theorem early (sx : Small x) (sy : Small y) (e : EqP x y d) (v : x d ≠ y d)
    (dn : d<n) (a : R x (d+1) ≺ R (flip y n d) (d+1)) (l : 0<i) (b : i≤d) :
    x ≺ R (flip y n d) i := by
  have t : EqP (R x i) (R (flip y n d) i) (d+1-i) :=
    (swapPrefix dn e v).tail (by omega)
  by_cases c : EqP x (R x i) (d+1-i)
  · apply (sx i).lt
    apply t.up (c.par.symm.trans (splitEven sy e v l b c))
    rwa [rr,rr,Nat.add_sub_of_le (show i≤d+1 by omega)]
  exact t.non (fun p => c p.sym) (sx i)

theorem late (h : Next n x y) (b : flip y n d ≺ y)
    (a : x ≺ flip y n d) (e : ∀ i, 0<i → i≤d → x ≺ R (flip y n d) i) :
    ∃ i, d<i ∧ i<n ∧ R (flip y n d) i ≼ x := by
  obtain ⟨i,c,t⟩ := h.block (loopPer n _) b
  refine ⟨i,?_,c,t⟩
  by_cases z : i=0
  · rw [z,r0] at t; exact False.elim (t a)
  exact Nat.lt_of_not_ge (fun l => t (e _ (by omega) l))

theorem Tlarger (h : Next n x y) (f : First x y d) (dn : d<n)
    (a : R x (d+1) ≺ R (flip y n d) (d+1)) : False := by
  have w := swapPrefix dn f.eq f.ne
  have b : flip y n d ≺ y := ⟨d,f.move w (erefl _ _)⟩
  obtain ⟨i,l,t,q⟩ := late h b (w.up f.even a)
    (fun _ => early h.sx h.sy f.eq f.ne dn a)
  have c := flipTail (k:=d) y (Nat.le_of_lt t) l
  have u := interval q (h.lt.le.tr (h.sy i)) c.sym
  have v := interval (q.tr h.lt.le) (h.sy i) c.sym
  have m := u.sym.tr v
  have r : n-i≤d := Nat.le_of_not_lt (fun z => f.ne (m d z))
  have B := v.sym.tr c.sym
  have par : P y (n-i)=false := by
    apply Bool.eq_false_iff.mpr; intro o
    have J := c.sym.rev (v.par.trans o) (q.tr (h.lt.le.tr (h.sy i)))
    rw [rr,rr,Nat.add_sub_of_le (Nat.le_of_lt t),show R y n=y from h.py,
        show R (flip y n d) n=_ from loopPer n _] at J
    exact J b
  have U := B.cancel par (h.sy i)
  rw [rr,Nat.add_sub_of_le (Nat.le_of_lt t),show R y n=y from h.py] at U
  have S := U.antisym (h.sy _)
  have F : EqP y (R y (n-i)) (d+1-(n-i)) := by rw [S]; exact erefl _ _
  have G := splitEven h.sx f.eq.sym (Ne.symm f.ne) (by omega) r F
  have p := pa y (n-i) (d+1-(n-i))
  rw [Nat.add_sub_of_le (show n-i≤d+1 by omega),par,S,G,f.odd] at p
  contradiction

theorem pastBorder (h : Next n x y) (g : Good x n) (f : First x y d)
    (t : i<n) (l : d<i) (c : EqP x (R x i) (n-i)) (o : P x (n-i)=true)
    (B : d+1<n-i) : False := by
  have endgame : ∀ k, d<k → k<n → (∀ j, j<n → x ≺ R (flip x n k) j) → False := by
    intro k a b L
    have W : flip x n k ≺ y :=
      ⟨d,f.move ((flipP x b).sub a) (erefl _ _)⟩
    obtain ⟨j,u,v⟩ := h.block (loopPer n _) W
    exact v (L j u)
  cases p : P x n with
  | false =>
    obtain ⟨k,K⟩ := maxCut h.pos p
    have z := location h.sx g p K (by omega) (by omega) (by omega) c o
    cases k with
    | zero => omega
    | succ k => exact endgame k (by omega) (Nat.lt_of_succ_le K.2.1) (fun _ => escapeEven h.sx g h.px p K)
  | true =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1+1 := ⟨n-2,by omega⟩
    exact endgame k (by omega) (by omega) (fun _ => escapeOdd h.sx g h.px p)

-- No candidate with an increasing flip at or after d can be blocked
-- by a rotation starting strictly beyond the flip.
theorem noLate (h : Next n x y) (g : Good x n) (f : First x y d)
    (dk : d≤k) (kn : k<n) (X : x ≺ flip x n k) (t : i<n)
    (l : k<i) (q : R (flip x n k) i ≼ x) : False := by
  have c := flipTail (k:=k) x (Nat.le_of_lt t) l
  have u := interval q (h.sx i) c.sym
  have v := u.sym.tr c.sym
  have o : P x (n-i)=true := by
    cases O : P x (n-i) with
    | true => rfl
    | false =>
      have J := c.sym.cancel (u.par.trans O) (q.tr (h.sx i))
      rw [rr,rr,Nat.add_sub_of_le (Nat.le_of_lt t),show R x n=x from h.px,
          show R (flip x n k) n=_ from loopPer n _] at J
      exact False.elim (J X)
  have Z := u.rev (u.par.trans o) q
  rw [rr,Nat.add_sub_of_le (Nat.le_of_lt t),show R (flip x n k) n=_ from loopPer n _] at Z
  have Q := interval (h.sx _) Z ((flipP x kn).sub dk)
  apply pastBorder h g f t (by omega) v o
  by_cases z : n-i≤d
  · have e := Q.sub (show d+1-(n-i) ≤ d by omega)
    have m := splitEven h.sy f.eq f.ne (by omega) z e
    have p := pa x (n-i) (d+1-(n-i))
    rw [Nat.add_sub_of_le (show n-i≤d+1 by omega),o,←e.par,m,f.even] at p
    contradiction
  have J : n-i≠d+1 := by intro U; rw [U,f.even] at o; contradiction
  omega

theorem Slarger (h : Next n x y) (g : Good x n) (f : First x y d) (dn : d<n)
    (a : R y (d+1) ≺ R (flip x n d) (d+1)) : False := by
  have w := swapPrefix dn f.eq.sym (Ne.symm f.ne)
  have b := w.down f.odd a
  have X := flipLt dn f.even
  obtain ⟨i,t,q⟩ := h.block (z:=flip x n d) (loopPer n _) b
  have l : d<i := by
    by_cases z : i=0
    · rw [z,r0] at q; exact False.elim (q X)
    exact Nat.lt_of_not_ge (fun m => q (h.lt.tr
      (early h.sy h.sx f.eq.sym (Ne.symm f.ne) dn a (by omega) m)))
  exact noLate h g f (by omega) dn X t l q

-- Additional conclusion needed for the lexical split/merge interpretation.
theorem nextOne (h : Next n x y) (g : Good x n) (f : First x y d)
    (kn : d+1<n) : x (d+1)=true := by
  apply Classical.byContradiction; intro bad
  have zero := Bool.eq_false_iff.mpr bad
  have X : x ≺ flip x n (d+1) := flipLt kn (by rw [P,f.even,zero]; rfl)
  have Y : flip x n (d+1) ≺ y := ⟨d,f.move (flipP x kn) (erefl _ _)⟩
  obtain ⟨i,t,q⟩ := h.block (z:=flip x n (d+1)) (loopPer n _) Y
  by_cases l : d+1<i
  · exact noLate h g f (by omega) kn X t l q
  by_cases a : i=0
  · rw [a,r0] at q; exact q X
  obtain ⟨j,b,c,e,ne⟩ := cyclic h.px kn t
  have D : i+j=d+1 := by omega
  have Q := interval q (h.sx i) e
  have A := Q.sym.tr e
  have par : P x j=false := by
    by_cases L : i≤d
    · have J : j=d+1-i := by omega
      rw [J] at A ⊢
      exact splitEven h.sy f.eq f.ne (by omega) L A
    rw [show j=0 by omega];rfl
  have E := (first_of_le (q.tr (h.sx i)) e ne).even
  rw [P,Q.par,par,R,D,flipAt x kn,zero] at E
  contradiction

theorem forward (h : Next n x y) (g : Good x n) : Edge x y n := by
  obtain ⟨d,f⟩ := h.lt
  have dn : d<n := by
    apply Nat.lt_of_not_ge; intro z
    exact f.ne (congrFun ((f.eq.sub z).all h.px h.py h.pos) d)
  by_cases c : EqP (R x (d+1)) (R y (d+1)) (n-(d+1))
  · refine ⟨d,dn,f.ne,fun i b ne => ?_⟩
    by_cases l : i<d
    · exact f.eq i l
    simpa [R,Nat.add_sub_of_le (show d+1≤i by omega)] using c (i-(d+1)) (by omega)
  have A := flipTail (k:=d) y (i:=d+1) dn (by omega)
  have B := flipTail (k:=d) x (i:=d+1) dn (by omega)
  rcases total (R x (d+1)) (R y (d+1)) with w|w
  · exact False.elim (Tlarger h f dn (A.non (fun p => c p.sym) w))
  · exact False.elim (Slarger h g f dn (B.non c w))
end DD

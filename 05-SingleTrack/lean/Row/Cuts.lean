import Row.Order
namespace DD
variable {x y z : W} {i j k n m r : Nat}

theorem beforeOne (h : Small x) (e : EqP x (R x (i+1)) r) (o : P x r = true) :
    x i = true := by
  apply Classical.byContradiction; intro b
  have g : ∀ t, t ≤ r → EqP x (R x i) t ∧ P x t = false ∧ ∀ j, j<t → x j = false := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨fun _ u => by omega,rfl,fun _ u => by omega⟩
    | succ t ih =>
      intro d
      obtain ⟨p,a,c⟩ := ih (by omega)
      have f : R x i t = false := by
        cases t with
        | zero => simpa [R] using Bool.eq_false_iff.mpr b
        | succ t =>
          have l := e t (by omega)
          rw [R,show i+1+t = i+(t+1) by omega] at l
          exact l.symm.trans (c t (by omega))
      have w : x t = false := by
        by_cases B : x t = false
        · exact B
        exact False.elim (h i ⟨t,p.sym,by rw [f]; exact Ne.symm B,by rw [P,p.par.symm,a,f];rfl⟩)
      refine ⟨p.ext (w.trans f.symm),by rw [P,w,a];rfl,fun j l => ?_⟩
      by_cases J : j=t
      · rwa [J]
      exact c j (by omega)
  have v := (g r (by omega)).2.1
  rw [o] at v; contradiction

theorem noSq (h : Small x) (e : EqP x (R x i) i) (o : P x i = true) : Per x i := by
  apply Classical.byContradiction; intro b
  have g := (h i).strict (Ne.symm b)
  have f := e.shrink o g
  obtain ⟨j,t⟩ := f
  have w : 0<i := by cases i <;> simp_all [P]
  have p : EqP x (R x i) (j+1) := by
    have d := t.eq.sym
    have z : EqP x (R x i) (i+j) := by
      intro a ha
      by_cases q : a<i
      · exact e a q
      · simpa [R,Nat.add_sub_of_le (show i≤a by omega)] using d (a-i) (by omega)
    exact z.sub (by omega)
  rw [rr] at t
  exact h (i+i) ⟨j,t.move (erefl _ _) p.sym⟩

def MaxCut (x : W) (n k : Nat) :=
  0<k ∧ k≤n ∧ P x k=false ∧ ∀ j, 0<j → j≤n → P x j=false → R x j ≼ R x k

theorem maxCut (hn : 0<n) (w : P x n=false) : ∃ k, MaxCut x n k := by
  obtain ⟨k,⟨a,b⟩,d,e⟩ := chooseBest (R x) (fun t => 0<t ∧ P x t=false)
    (fun u v => v ≼ u) irr (fun u v => total v u) (fun l h => h.tr l) n n ⟨hn,w⟩ (by omega)
  exact ⟨k,a,d,b,fun j hj dj pj => e j ⟨hj,pj⟩ dj⟩

theorem location (h : Small x) (g : Good x n)
    (w : P x n=false) (c : MaxCut x n k)
    (d : i+r=n) (a : 0<i) (b : 0<r) (e : EqP x (R x i) r) (o : P x r=true) :
    r<k := by
  obtain ⟨k0,kn,kp,best⟩ := c
  have u : P x i = true := by
    rw [←d,pa,←e.par,o] at w
    revert w; cases P x i <;> decide
  have ir : r<i := by
    apply Classical.byContradiction
    intro t
    have f := g i a (by omega) (noSq h (e.sub (by omega)) u)
    rw [u] at f; contradiction
  cases i with
  | zero => omega
  | succ i =>
    have v := beforeOne h e o
    rw [P,v] at u
    have q : P x i = false := by revert u; cases P x i <;> decide
    have z := best i (by omega) (by omega) q
    have vi : R x i 0 = true := by simpa [R] using v
    have vk := lead1 vi z
    have t := (eq1 vi vk).rev (oneP vi) z
    rw [rr,rr] at t
    have eq := interval (h (k+1)) t e
    apply Classical.byContradiction; intro D
    have ne : r ≠ k := by intro E; rw [E,kp] at o; contradiction
    have kk : P x (k+1)=true := by rw [P,kp,show x k=true by simpa [R] using vk]; rfl
    have bad := g (k+1) (by omega) (by omega) (noSq h (eq.sub (by omega)) kk)
    rw [kk] at bad; contradiction

-- Periodic continuation of a finite block.
def loop (n : Nat) (f : W) : W := fun i => f (i%n)
theorem loopPer (n : Nat) (f : W) : Per (loop n f) n := by
  funext i; simp [R,loop,Nat.add_mod_left]
def flip (x : W) (n k : Nat) := loop n (fun i => if i=k then !x i else x i)
theorem flipAt (x : W) (h : k<n) : flip x n k k = !x k := by simp [flip,loop,Nat.mod_eq_of_lt h]
theorem flipEq (x : W) (a : i<n) (b : i≠k) : flip x n k i = x i := by
  simp [flip,loop,Nat.mod_eq_of_lt a,b]
theorem flipP (x : W) (h : k<n) : EqP x (flip x n k) k :=
  fun i a => (flipEq x (by omega) (by omega)).symm
theorem flipLt (h : k<n) (e : P x (k+1)=false) : x ≺ flip x n k :=
  ⟨k,flipP x h,by rw [flipAt x h];cases x k <;> decide,e⟩
theorem flipTail (x : W) (a : i≤n) (b : k<i) :
    EqP (R x i) (R (flip x n k) i) (n-i) := by
  intro j hj; exact (flipEq x (by omega) (by omega)).symm
theorem flipPar (h : k<n) (e : P x (k+1)=false) (w : P x n=true) :
    P (flip x n k) n = false := by
  have b := (first_of_le (flipLt h e).le (flipP x h) (by rw [flipAt x h];cases x k <;> decide)).odd
  have m := (flipTail (k:=k) x (i:=k+1) h (by omega)).par
  rw [← Nat.add_sub_of_le h,pa,e,m] at w
  have e2 := pa (flip x n k) (k+1) (n-(k+1))
  rw [Nat.add_sub_of_le h,b] at e2
  rw [e2]
  simp at w; rw [w];rfl

theorem cyclic (p : Per x n) (h : k<n) (d : i<n) :
    ∃ j, j<n ∧ (i+j=k ∨ i+j=n+k) ∧
    EqP (R (flip x n k) i) (R x i) j ∧ R (flip x n k) i j ≠ R x i j := by
  have v : Per (flip x n k) n := loopPer _ _
  suffices ∃ j, j<n ∧ (i+j=k ∨ i+j=n+k) ∧ (k<i ∨ i+j=k) by
    obtain ⟨j,b,c,l⟩ := this
    refine ⟨j,b,c,?_,?_⟩
    · intro t ht; unfold R
      by_cases a : i+t<n
      · exact flipEq x a (by omega)
      · rw [show i+t = n+(i+t-n) by omega,v.atAdd,p.atAdd]
        exact flipEq x (by omega) (by omega)
    · unfold R
      rcases c with c|c
      · rw [c,flipAt x h]; cases x k <;> decide
      · rw [c,v.atAdd,p.atAdd,flipAt x h]; cases x k <;> decide
  by_cases g : i≤k
  · exact ⟨k-i,by omega,by omega,by omega⟩
  · exact ⟨n+k-i,by omega,by omega,by omega⟩
theorem wrap (h : Per x n) (a : i+j=k ∨ i+j=n+k) :
    R (R x i) (j+1) = R x (k+1) := by
  rw [rr,←Nat.add_assoc]
  rcases a with a|a
  · rw [a]
  · rw [a,Nat.add_assoc,h.add]
-- The upper side of a straddled flip, including the missed branch.
theorem upperBranch (s : Small x) (u : W) (a : x ≼ u)
    (e : EqP x u j) (b : P x j=true)
    (c : R u j 0 = true) (d : R u (j+1) ≼ u) : x=u := by
  have t := e.rev b a
  have w := lead1 c t
  have q : x j = u j := by simpa [R] using w.trans c.symm
  have eb := e.ext q
  have f : P x (j+1)=false := by rw [P,b,show x j=true by simpa [R] using w];rfl
  have g := eb.cancel f a
  have z : ∀ m, EqP x u m := by
    intro m
    induction m with
    | zero => exact fun _ h => by omega
    | succ m ih =>
      have p1 := interval (s (j+1)) (g.tr d) ih
      have p2 := interval ((s (j+1)).tr g) d ih
      apply ih.ext
      by_cases h : m<j+1
      · exact eb _ h
      have pp := (p1.sym.tr p2) (m-(j+1)) (by omega)
      simpa [R,Nat.add_sub_of_le (show j+1≤m by omega)] using pp
  exact funext fun i => z (i+1) _ (by omega)

theorem escapeEven (s : Small x) (g : Good x n) (p : Per x n) (w : P x n=false)
    (c : MaxCut x n (k+1)) (hi : i<n) : x ≺ R (flip x n k) i := by
  obtain ⟨_,kn,kp,best⟩ := c
  have v : Per (flip x n k) n := loopPer _ _
  apply Classical.byContradiction
  intro L
  have a : R (flip x n k) i ≼ x := L
  obtain ⟨j,b,d,e,ne⟩ := cyclic p kn hi
  have m := interval a (s i) e
  have f := first_of_le (a.tr (s i)) e ne
  by_cases q : R (flip x n k) i j = x j
  · have M := m.ext q
    have B := M.cancel f.even a
    rw [wrap v d] at B
    have X := best (j+1) (by omega) b (M.par.symm.trans f.even)
    have H := flipTail (k:=k) x (i:=k+1) kn (by omega)
    have Q : P (R x (k+1)) (n-(k+1)) = false := by
      rw [←Nat.add_sub_of_le kn,pa,kp] at w
      simpa using w
    have bad := H.sym.cancel (H.par.symm.trans Q) (B.tr X)
    rw [rr,rr,Nat.add_sub_of_le kn,show R x n=x from p,show R (flip x n k) n=_ from v] at bad
    exact bad (flipLt kn kp)
  have E : EqP x (R x i) (j+1) := by
    apply (m.sym.tr e).ext
    revert ne q
    cases x j <;> cases R (flip x n k) i j <;> cases R x i j <;> decide
  have o := E.par.trans f.odd
  have u : P x i = true := by
    have H := pa x i (j+1)
    rw [←Nat.add_assoc, f.odd] at H
    have B : P x (i+j+1) = false := by
      rcases d with d|d
      · rw [d,kp]
      · rw [d,Nat.add_assoc,pa,w,show R x n=x from p,kp]; rfl
    rw [B] at H; revert H; cases P x i <;> decide
  cases i with
  | zero => contradiction
  | succ i =>
    have t := beforeOne s E o
    rw [P,t] at u
    have u' : P x i = false := by revert u; cases P x i <;> decide
    have I : R x i 0 = true := by simpa [R] using t
    have B : R x i ≼ R x (k+1) := by
      by_cases h : i=0
      · rw [h,r0]; exact s _
      exact best i (by omega) (by omega) u'
    have K := lead1 I B
    have D := (eq1 I K).rev (oneP I) B
    rw [rr,rr] at D
    have H : x = R x (i+1) := by
      apply upperBranch s _ (s _) E o
      · rwa [wrap p d]
      · rw [rr,show i+1+(j+1+1)=i+1+(j+1)+1 by omega,←rr,←rr,wrap p d,rr]; exact D
    have Z := g (i+1) (by omega) hi H.symm
    rw [P,t,u'] at Z; contradiction

theorem startsZero (s : Small x) (g : Good x n) (a : 1<n) : x 0 = false := by
  apply Bool.eq_false_iff.mpr; intro l
  have z : ∀ j, x j=true := fun j => by simpa [R] using lead1 l (s j)
  have w := g 1 (by omega) a (by funext j; exact (z _).trans (z _).symm)
  rw [oneP l] at w; contradiction

theorem oddInterval (p : Per x (k+1+1)) (w : P x (k+1+1)=true)
    (kp : P x (k+1)=false) (a : x ≼ R x i) (b : R x i ≼ flip x (k+1+1) k) :
    Per x i := by
  have kn : k<k+1+1 := by omega
  have e := interval a b (flipP x kn)
  have f := (p.par i).trans w
  by_cases d : x k = R x i k
  · have m := e.ext d
    have q := m.par
    rw [P] at w f
    rw [←q] at f
    have z : x (k+1) = R x i (k+1) := by
      revert w f
      cases P x (k+1) <;> cases x (k+1) <;> cases R x i (k+1) <;> decide
    exact ((m.ext z).all p (p.rot _) (by omega)).symm
  have t := e.sym.tr (flipP x kn)
  have v : R x i k = flip x (k+1+1) k k := by
    rw [flipAt x kn]
    revert d; cases x k <;> cases R x i k <;> decide
  have c := t.ext v
  have h : R x i (k+1) ≠ flip x (k+1+1) k (k+1) := by
    intro u
    have m := (c.ext u).par
    rw [flipPar kn kp w,f] at m; contradiction
  have L := (first_of_le b c h).even
  rw [f] at L; contradiction

theorem escapeOdd (s : Small x) (g : Good x (k+1+1)) (p : Per x (k+1+1))
    (w : P x (k+1+1)=true) (hi : i<k+1+1) : x ≺ R (flip x (k+1+1) k) i := by
  have kn : k<k+1+1 := by omega
  have last := beforeOne (i:=k+1) s (by rw [show R x (k+1+1)=x from p]; exact erefl _ _) w
  have kp : P x (k+1)=false := by
    rw [P,last] at w; revert w; cases P x (k+1) <;> decide
  have I : R x (k+1) 0=true := by simpa [R] using last
  have v : Per (flip x (k+1+1) k) (k+1+1) := loopPer _ _
  by_cases u : i=0
  · rw [u,r0]; exact flipLt kn kp
  by_cases l : i=k+1
  · apply fbit (startsZero s g (by omega))
    rw [l,R,Nat.add_zero,flipEq x (by omega) (by omega),last]
  apply Classical.byContradiction; intro L
  have a : R (flip x (k+1+1) k) i ≼ x := L
  obtain ⟨j,b,d,e,ne⟩ := cyclic p kn hi
  have m := interval a (s i) e
  have f := first_of_le (a.tr (s i)) e ne
  by_cases q : R (flip x (k+1+1) k) i j = x j
  · have M := m.ext q
    have B := M.cancel f.even a
    rw [wrap v d] at B
    have A : R (flip x (k+1+1) k) (k+1) 0=true := by
      rw [R,Nat.add_zero,flipEq x (by omega) (by omega),last]
    have C := lead1 A B
    have t := (eq1 A C).rev (oneP A) B
    rw [rr,rr,show R (flip x (k+1+1) k) (k+1+1)=_ from v] at t
    have r := oddInterval p w kp (s _) t
    have z := g _ (by omega) (by omega) r
    rw [P,M.par.symm.trans f.even,show x (j+1)=true by simpa [R] using C] at z
    contradiction
  have E : EqP x (R x i) (j+1) := by
    apply (m.sym.tr e).ext
    revert ne q
    cases x j <;> cases R (flip x (k+1+1) k) i j <;> cases R x i j <;> decide
  have H : x = R x i := by
    apply upperBranch s _ (s _) E (E.par.trans f.odd)
    · rwa [wrap p d]
    · rw [rr,show i+(j+1+1)=k+1+1 by omega,show R x (k+1+1)=x from p]
      exact s _
  have z := g _ (by omega) hi H.symm
  have h := pa x i (j+1)
  rw [show i+(j+1)=k+1 by omega,kp,z,f.odd] at h; contradiction
end DD

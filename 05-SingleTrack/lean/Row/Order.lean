import Std
/-! Reflected Gray comparison of infinite bit streams. Only periodic streams
are used in the main theorem. Index 0 is the leftmost symbol. -/
namespace DD
abbrev W := Nat → Bool
def R (x : W) (i : Nat) : W := fun j => x (i+j)
def P (x : W) : Nat → Bool
  | 0 => false
  | i+1 => P x i ^^ x i
def EqP (x y : W) (m : Nat) := ∀ i, i < m → x i = y i
structure First (x y : W) (k : Nat) : Prop where
  eq : EqP x y k
  ne : x k ≠ y k
  even : P x (k+1) = false
def LtG (x y : W) := ∃ k, First x y k
def LeG (x y : W) := ¬ LtG y x
infix:50 " ≺ " => LtG
infix:50 " ≼ " => LeG
def Per (x : W) (n : Nat) := R x n = x
def Small (x : W) := ∀ i, x ≼ R x i
def Big (x : W) := ∀ i, R x i ≼ x
def Edge (x y : W) (n : Nat) :=
  ∃ k, k < n ∧ x k ≠ y k ∧ ∀ i, i < n → i ≠ k → x i = y i
def Good (x : W) (n : Nat) :=
  ∀ i, 0 < i → i < n → Per x i → P x i = false
variable {x y z u v : W} {i j k n m : Nat}

@[simp] theorem r0 (x : W) : R x 0 = x := by funext j; simp [R]
theorem rr (x : W) (i j : Nat) : R (R x i) j = R x (i+j) := by
  funext a; simp [R,Nat.add_assoc]
theorem Per.add (h : Per x n) (i : Nat) : R x (n+i) = R x i := by
  rw [← rr, show R x n = x from h]
theorem Per.rot (h : Per x n) (i : Nat) : Per (R x i) n := by
  unfold Per; rw [rr,Nat.add_comm,h.add]
theorem Per.atAdd (h : Per x n) (i : Nat) : x (n+i) = x i := congrFun h i
theorem Per.red (h : Per x n) (i : Nat) : R x (i%n) = R x i := by
  have g : ∀ a b, R x (a+n*b) = R x a := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, show a+(n*b+n)=n+(a+n*b) by omega,h.add,ih]
  exact (g (i%n) (i/n)).symm.trans (congrArg (R x) (Nat.mod_add_div i n))
theorem Per.bit (h : Per x n) (i : Nat) : x (i%n) = x i := by
  simpa [R] using congrFun (h.red i) 0
theorem EqP.sym (a : EqP x y i) : EqP y x i := fun j hj => (a j hj).symm
theorem EqP.tr (a : EqP x y i) (b : EqP y z i) : EqP x z i :=
  fun j hj => (a j hj).trans (b j hj)
theorem EqP.sub (a : EqP x y i) (b : j ≤ i) : EqP x y j :=
  fun k hk => a k (by omega)
theorem EqP.tail (a : EqP x y i) (b : j+k ≤ i) : EqP (R x j) (R y j) k :=
  fun l hl => a _ (by omega)
theorem EqP.ext (a : EqP x y i) (b : x i = y i) : EqP x y (i+1) := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ b
  · exact a j (by omega)
theorem EqP.par (a : EqP x y i) : P x i = P y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [P,P,ih (a.sub (by omega)),a i (by omega)]
theorem EqP.all (a : EqP x y n) (b : Per x n) (c : Per y n) (d : 0<n) : x = y := by
  funext i; rw [← b.bit i, ← c.bit i]; exact a _ (Nat.mod_lt _ d)
theorem pa (x : W) (i j : Nat) : P x (i+j) = (P x i ^^ P (R x i) j) := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [←Nat.add_assoc,P,ih,P,Bool.xor_assoc]; rfl
theorem Per.par (h : Per x n) (i : Nat) : P (R x i) n = P x n := by
  have e := pa x i n
  rw [Nat.add_comm, pa, show R x n = x from h] at e
  revert e; cases P x n <;> cases P x i <;> cases P (R x i) n <;> decide
theorem First.odd (a : First x y i) : P y (i+1) = true := by
  have b := a.even
  have d := a.ne
  rw [P,a.eq.par] at b
  rw [P]
  revert b d; cases P y i <;> cases x i <;> cases y i <;> decide
theorem First.move (a : First x y i) (b : EqP x z (i+1)) (c : EqP y u (i+1)) :
    First z u i := by
  refine ⟨(b.sym.sub (by omega) : EqP z x i) |>.tr
    (a.eq.tr (c.sub (by omega))), ?_, b.par.symm.trans a.even⟩
  rw [← b i (by omega),← c i (by omega)]; exact a.ne
theorem erefl (x : W) (i : Nat) : EqP x x i := fun _ _ => rfl
theorem LtG.tr (a : x ≺ y) (b : y ≺ z) : x ≺ z := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  by_cases q : i < j
  · exact ⟨i,h.move (erefl _ _) (g.eq.sub q)⟩
  by_cases t : j < i
  · exact ⟨j,g.move (h.eq.sym.sub t) (erefl _ _)⟩
  have e : j=i := by omega
  subst j
  have f := g.even; rw [h.odd] at f; contradiction
theorem irr (x : W) : x ≼ x := by rintro ⟨_,a⟩; exact a.ne rfl
theorem LtG.le (a : x ≺ y) : x ≼ y := fun b => irr _ (a.tr b)
theorem LeG.antisym (a : x ≼ y) (b : y ≼ x) : x=y := by
  have e : ∀ j, EqP x y j := by
    intro j
    induction j with
    | zero => exact fun _ h => by omega
    | succ j ih =>
      apply ih.ext
      apply Classical.byContradiction; intro h
      cases z : P x (j+1) with
      | false => exact b ⟨_,ih,h,z⟩
      | true =>
        have t : P y (j+1) = false := by
          rw [P,←ih.par]; rw [P] at z
          revert h z; cases x j <;> cases y j <;> cases P x j <;> decide
        exact a ⟨_,ih.sym,Ne.symm h,t⟩
  exact funext fun i => e (i+1) i (by omega)
theorem LeG.strict (a : x ≼ y) (b : x≠y) : x ≺ y :=
  Classical.byContradiction fun c => b (a.antisym c)
theorem LeG.lt (a : x ≼ y) (b : y ≺ z) : x ≺ z := by
  by_cases c : x = y
  · rwa [c]
  · exact (a.strict c).tr b
theorem LtG.transLe (a : x ≺ y) (b : y ≼ z) : x ≺ z := by
  by_cases c : y=z
  · rwa [←c]
  · exact a.tr (b.strict c)
theorem LeG.tr (a : x ≼ y) (b : y ≼ z) : x ≼ z := fun c => a (b.lt c)
theorem interval (a : x ≼ y) (b : y ≼ z) (h : EqP x z k) : EqP x y k := by
  by_cases e : x=y
  · subst y; exact erefl _ _
  obtain ⟨i,f⟩ := a.strict e
  by_cases g : i < k
  · exact False.elim (b ⟨_, f.move (h.sub g) (erefl _ _)⟩)
  exact f.eq.sub (by omega)
theorem first_of_le (a : x ≼ y) (b : EqP x y i) (d : x i ≠ y i) : First x y i := by
  obtain ⟨j,f⟩ := a.strict (fun e => d (congrFun e _))
  have h : j=i := by
    by_cases g : j<i
    · exact False.elim (f.ne (b j g))
    by_cases l : i<j
    · exact False.elim (d (f.eq i l))
    omega
  exact h ▸ f
theorem First.prepend (h : First (R x i) (R y i) j) (e : EqP x y i) :
    EqP x y (i+j) ∧ x (i+j) ≠ y (i+j) ∧ P x (i+j+1) = P x i := by
  refine ⟨?_,h.ne,?_⟩
  · intro t ht
    by_cases a : t<i
    · exact e t a
    · have g := h.eq (t-i) (by omega)
      simpa [R,Nat.add_sub_of_le (show i ≤ t by omega)] using g
  · rw [Nat.add_assoc,pa,h.even]; simp
theorem EqP.up (h : EqP x y i) (p : P x i = false) (b : R x i ≺ R y i) : x ≺ y := by
  obtain ⟨j,g⟩ := b
  obtain ⟨e,d,a⟩ := g.prepend h
  exact ⟨_,e,d,a.trans p⟩
theorem EqP.down (h : EqP x y i) (p : P x i = true) (b : R x i ≺ R y i) : y ≺ x := by
  obtain ⟨j,g⟩ := b
  obtain ⟨e,d,a⟩ := g.prepend h
  refine ⟨_,e.sym,Ne.symm d,?_⟩
  have o := g.odd
  rw [Nat.add_assoc,pa,h.par.symm,p,o]; rfl
theorem EqP.cancel (h : EqP x y i) (p : P x i = false) (a : x ≼ y) : R x i ≼ R y i :=
  fun b => a (h.sym.up (h.par.symm.trans p) b)
theorem EqP.rev (h : EqP x y i) (p : P x i = true) (a : x ≼ y) : R y i ≼ R x i :=
  fun b => a (h.down p b)
theorem EqP.shrink (h : EqP x y i) (p : P x i = true) (a : x ≺ y) : R y i ≺ R x i := by
  apply (h.rev p a.le).strict
  intro e
  obtain ⟨j,f⟩ := a
  by_cases b : j<i
  · exact f.ne (h j b)
  · apply f.ne
    simpa [R,Nat.add_sub_of_le (show i≤j by omega)] using congrFun e.symm (j-i)
theorem EqP.non (h : EqP x y i) (a : ¬ EqP x z i) (b : z ≼ x) : z ≺ y :=
  Classical.byContradiction fun c => a (h.tr (interval c b h.sym))
theorem EqP.less (h : EqP x y i) (a : ¬ EqP x z i) (b : x ≼ z) : y ≺ z :=
  Classical.byContradiction fun c => a (interval b c h)
theorem fbit (a : x 0 = false) (b : y 0 = true) : x ≺ y := by
  exact ⟨0,fun _ h => by omega,by simp [a,b],by simp [P,a]⟩
theorem lead1 (a : x 0 = true) (b : x ≼ y) : y 0 = true := by
  cases e : y 0 with
  | false => exact False.elim (b (fbit e a))
  | true => rfl
theorem oneP (a : x 0 = true) : P x 1 = true := by simp [P,a]
theorem eq1 (a : x 0 = true) (b : y 0 = true) : EqP x y 1 := by
  intro i hi; have : i=0 := by omega
  rw [this,a,b]
theorem chooseBest (F : Nat → W) (A : Nat → Prop) (ord : W → W → Prop)
    (refl : ∀ x, ord x x) (tot : ∀ x y, ord x y ∨ ord y x)
    (trans : ∀ {x y z}, ord x y → ord y z → ord x z)
    (b t : Nat) (hb : A b) (hbt : b ≤ t) :
    ∃ k, A k ∧ k ≤ t ∧ ∀ i, A i → i ≤ t → ord (F k) (F i) := by
  suffices ∃ k, A k ∧ k ≤ t ∧ ∀ i, A i → i ≤ t → ord (F k) (F i) from this
  have g : ∀ u, ∃ k, A k ∧ k ≤ max b u ∧ ∀ i, A i → i ≤ u → ord (F k) (F i) := by
    intro u
    induction u with
    | zero =>
      by_cases h : A 0
      · exact ⟨0,h,by omega,fun i _ hi => by rw [show i=0 by omega]; apply refl⟩
      exact ⟨b,hb,by omega,fun i ha hi => False.elim (h (by rwa [← show i=0 by omega]))⟩
    | succ u ih =>
      obtain ⟨k,a,d,c⟩ := ih
      by_cases h : A (u+1) ∧ ord (F (u+1)) (F k)
      · refine ⟨u+1,h.1,by omega,fun i hi l => ?_⟩
        by_cases e : i=u+1
        · rw [e]; apply refl
        exact trans h.2 (c i hi (by omega))
      refine ⟨k,a,by omega,fun i hi l => ?_⟩
      by_cases e : i=u+1
      · subst i
        exact (tot _ _).resolve_right (fun x => h ⟨hi,x⟩)
      exact c i hi (by omega)
  simpa [Nat.max_eq_right hbt] using g t
theorem total (x y : W) : x ≼ y ∨ y ≼ x := by
  by_cases h : y ≺ x
  · exact Or.inr h.le
  exact Or.inl h
theorem leastRot (h : Per x n) (hn : 0<n) : ∃ i, i<n ∧ Small (R x i) := by
  obtain ⟨i,_,a,b⟩ := chooseBest (R x) (fun _ => True) LeG irr total LeG.tr 0 (n-1) trivial (by omega)
  refine ⟨i,by omega,fun j => ?_⟩
  rw [rr,←h.red (i+j)]
  exact b _ trivial (Nat.le_sub_one_of_lt (Nat.mod_lt _ hn))
structure Next (n : Nat) (x y : W) : Prop where
  pos : 0<n
  px : Per x n
  py : Per y n
  sx : Small x
  sy : Small y
  lt : x ≺ y
  gap : ∀ z, Per z n → Small z → x ≺ z → z ≺ y → False
theorem Next.block (h : Next n x y) (p : Per z n) (b : z ≺ y) :
    ∃ i, i<n ∧ R z i ≼ x := by
  obtain ⟨i,d,c⟩ := leastRot p h.pos
  have a : R z i ≼ z := by
    have f := c (n-i)
    rw [rr,Nat.add_sub_of_le (by omega), show R z n = z from p] at f
    exact f
  exact ⟨i,d,fun l => h.gap _ (p.rot i) c l (a.lt b)⟩
end DD

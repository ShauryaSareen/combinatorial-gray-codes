import Links
namespace DD.Blocks
variable {h d D m k u i : Nat} {x w z : W}

structure Later (w : W) (d : Nat) : Prop where
  head : w d=true
  echo : EqP (R w d) (R w (d+d)) (d-1)
  prime : ∃ y, Root y d ∧ EqP (R w d) y d

structure Earlier (w x : W) (h m : Nat) (s : W) : Prop where
  prim : Root x (h+1)
  twin : Root (flip x (h+1) h) (h+1)
  first : w (h+1)=true
  second : EqP (R w (h+1)) (alt h x (s 1)) (h+1) ∨
    (∀ i, 0<i → i<h+1 → i%2=0 → R w (h+1) i=false)
  blocks : ∀ a, 2≤a → a<m → EqP (R w ((h+1)*a)) (alt h x (s a)) (h+1)
  sorted : ∀ a b, 2≤a → a≤b → b+1<m → s a=true → s b=true

theorem both (r : Root x (h+1)) (q : Root (flip x (h+1) h) (h+1)) :
    BothPrimitive (h+1) (fun a => x (a-1)) := by
  intro g per eq t p u pt
  have f : EqP (R g 1) x h := by
    intro j l
    rw [R,eq (1+j) (by rw [Nat.mod_eq_of_lt (by omega : 1+j<h+1)];omega),
       Nat.mod_eq_of_lt (by omega : 1+j<h+1)]
    simp
  have l : ∀ y, Root y (h+1) → EqP (R g 1) y (h+1) → False := by
    intro y ry a
    have b := a.all (per.rot _) ry.2.1 ry.1
    exact Nat.not_le_of_lt u (ry.2.2 _ p (by rw [←b];exact pt.rot _))
  by_cases e : R g 1 h=x h
  · exact l _ r (f.ext e)
  apply l _ q
  apply (f.tr (flipP _ (by omega))).ext
  rw [flipAt x (by omega)]
  cases a : R g 1 h <;> cases b : x h <;> simp_all

theorem oneBased (p : 0<d) (l : d<j) (v : j<d*m) (z : j%d≠0) :
    1≤j/d ∧ j/d<m ∧ d*(j/d)+(j%d-1)=j-1 := by
  have g := Nat.mod_add_div j d
  refine ⟨(Nat.le_div_iff_mul_le p).mpr (by simp;omega),
    (Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm]),?_⟩
  omega

theorem divisible {s : W} (small : Earlier w x h m s) (large : Later w D)
    (order : h+1<D) (odd : D%2=(h+1)%2) (size : 3*D≤(h+1)*m) : h+1 ∣ D := by
  have p : 0<h+1 := by omega
  apply forces_divisor p order (fun a => x (a-1)) (fun j => w (j-1)) (both small.prim small.twin)
  · intro j l v nz
    obtain ⟨a,b,c⟩ := oneBased p (by omega : h+1<j) (by omega : j<(h+1)*m) nz
    have z : EqP (R w ((h+1)*(j/(h+1)))) (alt h x (s (j/(h+1)))) (h+1) := by
      by_cases e : j/(h+1)=1
      · rw [e,Nat.mul_one]
        rcases small.second with f|f
        · exact f
        have g := Nat.mod_lt j p
        rw [e,Nat.mul_one] at c
        have t := f (D-(h+1)) (by omega) (by omega) (by omega)
        rw [R,Nat.add_sub_of_le (by omega),large.head] at t
        contradiction
      exact small.blocks _ (by omega) b
    have u := Nat.mod_lt j p
    have f := ((z.sub (show h≤h+1 by omega)).tr (altPre _).sym) (j%(h+1)-1) (by omega)
    rwa [R,c] at f
  intro j l v
  have e := large.echo (j-D-1) (by omega)
  rwa [R,R,show D+(j-D-1)=j-1 by omega,show D+D+(j-D-1)=j+D-1 by omega] at e

theorem incompatible {s : W} (small : Earlier w x h m s) (large : Later w D)
    (order : h+1<D) (odd : D%2=1) (size : 3*D≤(h+1)*m) (odd' : (h+1)%2=1) : False := by
  obtain ⟨q,e⟩ := divisible small large order (by omega) size
  have oq : q%2=1 := by
    rw [e,Nat.mul_mod,odd'] at odd
    simpa using odd
  have q3 : 3≤q := by
    by_cases a : q<2
    · have := Nat.mul_le_mul_left (h+1) (show q≤1 by omega)
      rw [Nat.mul_one] at this;omega
    omega
  have u : 3*q≤m := by
    rw [e,Nat.mul_left_comm] at size
    exact Nat.le_of_mul_le_mul_left size (by omega)
  have z : EqP (alt h x (s q)) (alt h x (s (2*q))) (h+1) := by
    have a := small.blocks q (by omega) (by omega)
    have b := small.blocks (2*q) (by omega) (by omega)
    rw [←e] at a
    rw [←Nat.mul_assoc,Nat.mul_right_comm,←e,Nat.mul_two] at b
    exact (a.sym.tr (large.echo.sub (by omega))).tr b
  have rep : s q=s (2*q) := by
    have g := z.par
    rw [altPar,altPar] at g
    revert g;cases P x (h+1) <;> cases s q <;> cases s (2*q) <;> decide
  apply mixedImpossible (q:=q) s (fun a b l r v => small.sorted a b (by omega) r (by omega)) _ rep
  apply Classical.byContradiction
  intro N
  obtain ⟨y,ry,a⟩ := large.prime
  let X := alt h x (s q)
  have px : Per X (h+1) := by
    unfold X alt;split
    · exact small.twin.2.1
    exact small.prim.2.1
  have eq : EqP (R w D) X D := by
    intro j lj
    let b := j/(h+1)
    have bn : 0≤b := Nat.zero_le _
    have l : b<q := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm,←e])
    have t : s (q+b)=s q := by
      apply Classical.byContradiction
      intro ne
      exact N ⟨q+b,q,by omega,by omega,by omega,by omega,ne⟩
    have z := small.blocks (q+b) (by omega) (by omega) (j%(h+1)) (Nat.mod_lt _ (Nat.succ_pos _))
    rw [t,R,Nat.mul_add,←e,Nat.add_assoc,show (h+1)*b+j%(h+1)=j by
      rw [Nat.add_comm];exact Nat.mod_add_div _ _] at z
    exact z.trans (px.bit j)
  have a' := (a.sym.tr eq).all ry.2.1 (px.extend ⟨q,e⟩) ry.1
  exact Nat.not_le_of_lt order (ry.2.2 _ (Nat.succ_pos h) (by rw [a'];exact px))
end DD.Blocks

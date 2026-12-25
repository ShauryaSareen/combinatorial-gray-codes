import Nest
/-! Property S, part 1. Words whose support is one orbit of their own rotational stabilizer, and every
word that the repair of the odd necklace list places next to such a word. -/
namespace DD
variable {x y z c : W} {i j k n e p : Nat}

/-- The ones form one orbit of the rotations fixing `x`: rotations starting at two ones coincide. -/
def OneOrbit (x : W) := ∀ i j, x i=true → x j=true → R x i=R x j

/-- Nonempty proper one-orbit support, with a period `d < n` (this excludes singletons). -/
def Spaced (n : Nat) (x : W) :=
  OneOrbit x ∧ (∃ i, x i=true) ∧ (∃ i, x i=false) ∧ ∃ d, 0<d ∧ d<n ∧ Per x d

/-- One flip, and any spaced end only gains a one on passing to the other end. -/
def Fine (n : Nat) (x y : W) :=
  Edge x y n ∧ (Spaced n x → ∀ i, x i=true → y i=true) ∧ (Spaced n y → ∀ i, y i=true → x i=true)

theorem Edge.swap (a : Edge x y n) : Edge y x n := by
  obtain ⟨i,l,h,t⟩ := a;exact ⟨i,l,h.symm,fun j u v => (t j u v).symm⟩
theorem Fine.swap (a : Fine n x y) : Fine n y x := ⟨a.1.swap,a.2.2,a.2.1⟩

theorem fromRot (p : Per x n) (hn : 0<n) (i j : Nat) : ∃ q, R (R x i) q=R x j := by
  refine ⟨n*i+j-i,?_⟩
  have := Nat.mul_le_mul_right i hn
  rw [rr,show i+(n*i+j-i)=n*i+j by omega,←rr,p.extend (Nat.dvd_mul_right _ _)]

theorem OneOrbit.rot (h : OneOrbit x) (k : Nat) : OneOrbit (R x k) := by
  intro i j a b;rw [rr,rr];exact h _ _ a b
theorem OneOrbit.unrot (p : Per x n) (hn : 0<n) (h : OneOrbit (R x k)) : OneOrbit x := by
  obtain ⟨q,e⟩ := fromRot p hn k 0
  rw [r0] at e;exact e ▸ h.rot q

theorem Spaced.unrot (p : Per x n) (hn : 0<n) (h : Spaced n (R x k)) : Spaced n x := by
  obtain ⟨a,⟨i,b⟩,⟨j,c⟩,d,d0,dn,q⟩ := h
  obtain ⟨t,e⟩ := fromRot p hn k 0
  rw [r0] at e
  exact ⟨a.unrot p hn,⟨_,b⟩,⟨_,c⟩,d,d0,dn,e ▸ q.rot t⟩

theorem Fine.rot (p : Per x n) (q : Per y n) (h : Fine n x y) (k : Nat) :
    Fine n (R x k) (R y k) := by
  have hn : 0<n := by obtain ⟨⟨i,l,_⟩,_⟩ := h;omega
  exact ⟨rotate_one p q h.1 k,fun s i a => h.2.1 (s.unrot p hn) _ a,
    fun s i a => h.2.2 (s.unrot q hn) _ a⟩

/-- A one-orbit word with a one in front has no other one in its primitive period. -/
theorem OneOrbit.zeros (h : OneOrbit x) (r : Root x e) (o : x 0=true) (i0 : 0<i) (l : i<e) :
    x i=false := by
  apply Bool.eq_false_iff.mpr;intro t
  have := r.2.2 i i0 (by unfold Per;rw [h i 0 t o,r0])
  omega
theorem OneOrbit.par (h : OneOrbit x) (r : Root x e) (o : x 0=true) :
    ∀ i, 0<i → i≤e → P x i=true := by
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro _ l
    by_cases a : i=0
    · subst a;exact oneP o
    rw [P,ih (by omega) (by omega),h.zeros r o (by omega) l];rfl
theorem OneOrbit.on (h : OneOrbit x) (r : Root x e) (o : x 0=true) (t : x i=true) : e ∣ i := by
  apply Nat.dvd_of_mod_eq_zero;apply Nat.eq_zero_of_not_pos;intro z
  have := h.zeros r o z (Nat.mod_lt _ r.1)
  rw [r.2.1.bit,t] at this;contradiction

/-- Two words with a common proper period cannot differ in exactly one place. -/
theorem noShortEdge (p0 : 0<p) (d : p ∣ n) (l : p<n) (a : Per x p) (b : Per y p) (h : Edge x y n) :
    False := by
  obtain ⟨k,kn,ne,t⟩ := h
  apply ne
  by_cases g : k+p<n
  · have := t (p+k) (by omega) (by omega)
    rwa [a.atAdd,b.atAdd] at this
  obtain ⟨q,rfl⟩ := d
  have q2 : 2≤q := by
    apply Classical.byContradiction;intro w
    have := Nat.mul_le_mul_left p (show q≤1 by omega)
    omega
  have := Nat.mul_le_mul_left p q2
  have f := t (k-p) (by omega) (by omega)
  have u := a.atAdd (k-p)
  have v := b.atAdd (k-p)
  rw [show p+(k-p)=k by omega] at u v
  rw [u,v,f]

namespace Blocks
namespace Data
variable {h m : Nat} (D : Data h)

theorem headG : D.G 0=true := by
  rcases D.kind with ⟨a,_⟩|⟨e,_⟩
  · exact lead1 D.headA a.lt.le
  rw [e];exact D.headA
theorem headH : D.H 0=true := by
  rcases D.kind with ⟨_,_,_,e⟩|⟨_,_,e⟩
  · rw [e];exact D.headA
  rw [(D.Hspecial e).1];exact D.headA
theorem headBlk (s : W) (i : Nat) : D.blk s i 0=true := by
  have := D.long
  unfold blk
  split
  · exact D.headG
  rw [←altPre _ 0 (by omega)]
  split
  · exact D.headH
  exact D.headA
theorem headAux {M : Nat} (s : W) (l : i<M) : D.aux M s ((h+1)*i)=true := by
  have := D.seq s l 0 (by omega)
  rw [R,Nat.add_zero] at this
  rw [this];exact D.headBlk s i

/-- No auxiliary cut endpoint has one-orbit support. -/
theorem auxNot (size : 2≤m) (s : W) : ¬OneOrbit (D.aux (m+1) s) := by
  intro O
  have L := D.long
  have H : ∀ i, i<m+1 → R (D.aux (m+1) s) ((h+1)*i)=D.aux (m+1) s := by
    intro i l
    have e := O ((h+1)*i) 0 (D.headAux s l) (by simpa using D.headAux s (show 0<m+1 by omega))
    rwa [r0] at e
  have g := D.init s (show 0<m+1 by omega)
  rcases D.kind with ⟨a,_,ev,_⟩|⟨e,_,u⟩
  · have b := D.seq s (show 2<m+1 by omega)
    rw [H 2 (by omega)] at b
    simp only [blk,if_neg (show (2:Nat)≠0 by omega),if_neg (show (2:Nat)≠1 by omega)] at b
    have t := g.sym.tr b
    have q := t.par
    rw [ev,altPar,D.ao] at q
    have s2 : s 2=true := by revert q;cases s 2 <;> decide
    rw [s2] at t
    have eq : D.G=flip D.A (h+1) h := t.all a.px (show Per (flip D.A (h+1) h) (h+1) from loopPer _ _) (by omega)
    have := a.lt
    rw [eq] at this
    exact irr _ (this.tr (D.tert 0).lt)
  have b := D.seq s (show 1<m+1 by omega)
  rw [H 1 (by omega)] at b
  simp only [blk,if_neg (show (1:Nat)≠0 by omega),if_true] at b
  have t := (g.sym.tr b) (h-1) (by omega)
  rw [←altPre _ (h-1) (by omega),e,u,flipAt _ (by omega)] at t
  revert t;cases D.A (h-1) <;> decide

/-- No first terminal cut endpoint has one-orbit support. -/
theorem tailNot (size : 2≤m) (b : Bool) : ¬OneOrbit (D.tailW m b) := by
  intro O
  have L := D.long
  have f := D.tfirst m b
  have g := D.lastBlock m 1 b (by omega)
  simp only [finalMask,if_neg (show (1:Nat)≠0 by omega),if_neg (show (1:Nat)≠m by omega)] at g
  have z : D.tailW m b 0=true := (f 0 (by omega)).trans D.headA
  have o : D.tailW m b ((h+1)*1)=true := (g 0 (by omega)).trans (D.headAlt true)
  rw [O _ 0 o z,r0] at g
  have t := (f.sym.tr g) h (by omega)
  rw [alt,if_pos rfl,flipAt _ (by omega)] at t
  revert t;cases D.A h <;> decide

/-- The upper end of a jump never has one-orbit support. -/
theorem partnerNot : ¬OneOrbit (flip D.A (h+1) h) := by
  intro O
  have r := D.altRoot true
  have a := D.headAlt true
  have p := altPar (h:=h) (x:=D.A) true
  simp only [alt,if_true] at r a p
  rw [O.par r a _ (by omega) (Nat.le_refl _),D.ao] at p
  contradiction

/-- The added edge at a spaced power only adds a one. -/
theorem openUp (O : OneOrbit D.A) :
    ∀ i, D.A i=true → D.seg (m+1) m false i=true := by
  intro i t
  have hn : 0<(h+1)*(m+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have pa : Per D.A ((h+1)*(m+1)) := D.prim.2.1.extend (Nat.dvd_mul_right _ _)
  rw [←pa.bit] at t
  rw [←(D.segPer (m+1) m false).bit]
  have l := Nat.mod_lt i hn
  obtain ⟨a,e⟩ := O.on D.prim D.headA t
  rw [e] at l ⊢
  exact D.headAux _ (Nat.lt_of_mul_lt_mul_left l)
end Data
end Blocks

open Blocks in
/-- The word before a spaced one in the unrepaired list is not obtained by deleting a one:
the auxiliary word U0 would lie strictly between them. -/
theorem incomingUp (h : OriginalNext n c x) (odd : n%2=1) (ed : Edge c x n) (s : Spaced n x) :
    ∀ i, x i=true → c i=true := by
  obtain ⟨O,on,off,d,d0,dn,pd⟩ := s
  have x0 : x 0=true := h.by'.head on
  have c0 : c 0=true := h.bx.head (nzAbove h.lt)
  obtain ⟨e,r⟩ := h.py.root h.pos
  have en : e<n := Nat.lt_of_le_of_lt (r.2.2 d d0 pd) dn
  obtain ⟨k,hk⟩ := r.dvd h.py
  have e1 : e≠1 := by
    rintro rfl
    obtain ⟨i,f⟩ := off
    have := r.2.1.bit i
    rw [Nat.mod_one,x0,f] at this;contradiction
  have par2 : e%2=1 ∧ k%2=1 := by
    rw [hk,Nat.mul_mod] at odd
    rcases Nat.mod_two_eq_zero_or_one e with a|a <;> rcases Nat.mod_two_eq_zero_or_one k with b|b <;>
      simp_all
  have k1 : k≠1 := by rintro rfl;rw [Nat.mul_one] at hk;omega
  have q := r.1
  obtain ⟨g,rfl⟩ : ∃ g, e=g+1 := ⟨e-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  have top := O.par r x0
  obtain ⟨D,hD⟩ := prepare r h.by' (top _ (by omega) (Nat.le_refl _)) (by omega) par2.1
  have size : 2≤m := by omega
  have G : D.G=D.A := by
    rcases D.kind with ⟨a,_⟩|⟨a,_⟩
    · exfalso
      obtain ⟨j,F⟩ := a.lt
      have ev := F.even
      by_cases l : j<g+1
      · rw [hD,top _ (by omega) (by omega)] at ev;contradiction
      have := EqP.all (F.eq.sub (show g+1≤j by omega)) a.py a.px a.pos
      exact F.ne (congrFun this j)
    exact a
  intro i t
  rw [←h.py.bit] at t
  rw [←h.px.bit]
  generalize hi : i%n=v at t
  have vn : v<n := hi ▸ Nat.mod_lt _ h.pos
  apply Classical.byContradiction;intro cv
  have cv : c v=false := Bool.eq_false_iff.mpr cv
  have v0 : v≠0 := by rintro rfl;rw [c0] at cv;contradiction
  obtain ⟨a,ha⟩ := O.on r x0 t
  have ve : g+1≤v := Nat.le_of_dvd (by omega) ⟨a,ha⟩
  have same : ∀ j, j<n → j≠v → c j=x j := by
    obtain ⟨w,_,_,f⟩ := ed
    intro j jn jv
    apply f j jn
    rintro rfl
    have := f v vn (Ne.symm jv)
    rw [t,cv] at this;contradiction
  let U := D.seg (m+1) m false
  have U0 : EqP U (R c (v-(g+1))) (g+1) := by
    have I := D.init (Data.run (m+1) m false) (show 0<m+1 by omega)
    rw [G,hD] at I
    intro j l
    refine (I j l).trans ?_
    rw [R,same _ (by omega) (by omega)]
    obtain ⟨a',rfl⟩ : ∃ a', a=a'+1 := ⟨a-1,by
      have : a≠0 := by rintro rfl;omega
      omega⟩
    rw [show v-(g+1)=(g+1)*a' by rw [ha,Nat.mul_succ];omega]
    exact (congrFun (introPar r.2.1 a') j).symm
  have U1 : U (g+1)=true := by simpa using D.headAux (Data.run (m+1) m false) (show 1<m+1 by omega)
  have F : First U (R c (v-(g+1))) (g+1) := by
    refine ⟨U0,?_,?_⟩
    · rw [U1,R,show v-(g+1)+(g+1)=v by omega,cv];decide
    have I := D.init (Data.run (m+1) m false) (show 0<m+1 by omega)
    rw [G] at I
    rw [P,U1]
    change (P (D.aux (m+1) _) (g+1) ^^ true)=false
    rw [I.par,D.ao];rfl
  have lo : x ≺ U := by
    rw [←hD]
    exact (D.tAhead size).tr ((D.tCut size).lt.tr (D.auxAhead size _))
  exact h.gap U (hk ▸ D.segPer (m+1) m false) (D.segBig (by omega) _ _) lo (LtG.transLe ⟨_,F⟩ (h.bx _))

/-- The word after a spaced one in the unrepaired list is the jump partner, never a neighbour. -/
theorem outgoingJump (h : OriginalNext n x y) (ed : Edge x y n) (s : Spaced n x) : False := by
  obtain ⟨O,on,_,d,d0,dn,pd⟩ := s
  have x0 : x 0=true := h.bx.head on
  obtain ⟨e,r⟩ := h.px.root h.pos
  have en : e<n := Nat.lt_of_le_of_lt (r.2.2 d d0 pd) dn
  have q := r.1
  obtain ⟨g,rfl⟩ : ∃ g, e=g+1 := ⟨e-1,by omega⟩
  have eq := h.uniqueRight (powerJump r h.bx (O.par r x0 _ q (Nat.le_refl _)) (r.dvd h.px) h.pos)
  exact noShortEdge q (r.dvd h.px) en r.2.1 (by rw [eq];exact loopPer _ _) ed

theorem consecutiveFine (h : OriginalNext n x y) (odd : n%2=1) (ed : Edge x y n) : Fine n x y :=
  ⟨ed,fun s => (outgoingJump h ed s).elim,incomingUp h odd ed⟩
end DD

import Blocks
namespace DD.Blocks
variable {h m i j t : Nat} {x y : W}

def alt (h : Nat) (x : W) (b : Bool) : W := if b then flip x (h+1) h else x

theorem altPre (b : Bool) : EqP x (alt h x b) h := by
  cases b
  · exact erefl _ _
  exact flipP _ (by omega)

theorem altEdge : Edge x (alt h x true) (h+1) := by
  refine ⟨h,by omega,?_,fun i hi ne => (flipEq x hi ne).symm⟩
  simp [alt,flipAt _ (show h<h+1 by omega)]

theorem altPar (b : Bool) : P (alt h x b) (h+1) = (P x (h+1) ^^ b) := by
  cases b
  · simp [alt]
  have e := flipParity (altEdge (x:=x) (h:=h))
  revert e;cases P x (h+1) <;> cases P (alt h x true) (h+1) <;> decide

structure Data (h : Nat) where
  A : W
  G : W
  H : W
  long : 2≤h
  odd : (h+1)%2=1
  prim : Root A (h+1)
  big : Big A
  ao : P A (h+1)=true
  kind : (OriginalNext (h+1) G A ∧ Edge G A (h+1) ∧ P G (h+1)=false ∧ H=A) ∨
    (G=A ∧ (∀ i, 0<i → i≤h+1 → P A i=true) ∧ H=flip A (h+1) (h-1))

theorem prepare (r : Root x (h+1)) (big : Big x) (ao : P x (h+1)=true)
    (length : 2≤h) (odd : (h+1)%2=1) : ∃ D : Data h, D.A=x := by
  rcases prior r.2.1 big ao r.1 odd with t|⟨c,a,b,e⟩
  · exact ⟨⟨x,x,_,length,odd,r,big,ao,Or.inr ⟨rfl,t,rfl⟩⟩,rfl⟩
  exact ⟨⟨x,c,x,length,odd,r,big,ao,Or.inl ⟨a,b,e,rfl⟩⟩,rfl⟩

namespace Data
variable (D : Data h)
def blk (s : W) (i : Nat) : W :=
  if i=0 then D.G else alt h (if i=1 then D.H else D.A) (s i)
def aux (m : Nat) (s : W) := word (h+1) m (D.blk s)
def term (m : Nat) (s : W) := word (h+1) m (fun i => alt h D.A (s i))
theorem seq (s : W) (u : i<m) :
    EqP (R (D.aux m s) ((h+1)*i)) (D.blk s i) (h+1) := cell _ (by omega) u
theorem init (s : W) (u : 0<m) : EqP (D.aux m s) D.G (h+1) := by
  simpa [blk] using D.seq s u

theorem Hspecial (H : D.H=flip D.A (h+1) (h-1)) :
    D.H 0=D.A 0 ∧ P D.H h ≠ P D.A h ∧ P D.H (h+1)≠P D.A (h+1) := by
  have hi := D.long
  have f : Edge D.A D.H h := by
    rw [H]
    exact ⟨h-1,by omega,by simp [flipAt _ (show h-1<h+1 by omega)],
      fun i a b => (flipEq _ (by omega : i<h+1) b).symm⟩
  have g : Edge D.A D.H (h+1) := by
    rw [H]
    exact ⟨h-1,by omega,by simp [flipAt _ (show h-1<h+1 by omega)],
      fun i a b => (flipEq _ a b).symm⟩
  exact ⟨by rw [H,flipEq _ (by omega) (by omega)],(flipParity f).symm,(flipParity g).symm⟩

theorem pairParity : (P D.G (h+1) ^^ P D.H (h+1))=true := by
  rcases D.kind with ⟨_,_,e,f⟩|⟨g,_,f⟩
  · rw [e,f,D.ao];rfl
  have w := (D.Hspecial f).2.2
  rw [g,D.ao];rw [D.ao] at w
  cases a : P D.H (h+1) <;> simp_all

theorem canonical (size : 3≤m) (s : W) : Big (D.aux m s) := by
  have I := D.init s (show 0<m by omega)
  have hi := D.long
  rcases D.kind with ⟨p,ed,e,H⟩|⟨g,top,H⟩
  · apply regularCanonical p e ed D.prim D.ao D.odd size (periodic (D.blk s)) I
    intro a l u
    have f := D.seq s u
    simp only [blk,if_neg (show a≠0 by omega),H,ite_self,alt] at f
    split at f
    · exact Or.inr f
    exact Or.inl f
  rw [g] at I
  have S := D.Hspecial H
  have f : P D.H h=false := by
    have := S.2.1
    rw [top h (by omega) (by omega)] at this
    cases a : P D.H h <;> simp_all
  have hd : D.A 0=true := by
    have := top 1 (by omega) (by omega);simpa [P] using this
  apply specialCanonical (show 0<h+1 by omega) size (show Per (D.aux m s) ((h+1)*m) from periodic _)
  · intro l u v;rw [(I.sub v).par,top l u v]
  · intro a l
    have e := D.seq s l 0 (by omega)
    rw [R,Nat.add_zero] at e
    rw [e,blk,g]
    split
    · exact hd
    rw [←altPre _ 0 (by omega)]
    split <;> simp [S.1,hd]
  intro a l ne
  have B : EqP (R (D.aux m s) (h+1)) D.H h := by
    have q := D.seq s (show 1<m by omega)
    simp only [Nat.mul_one,blk,if_neg (show (1:Nat)≠0 by omega),if_true] at q
    exact (q.sub (by omega)).tr (altPre _).sym
  have C : EqP (R (D.aux m s) ((h+1)*a)) D.A h := by
    have q := D.seq s l
    rw [blk,g,if_neg ne] at q
    split at q
    · exact q.sub (by omega)
    exact (q.sub (by omega)).tr (altPre _).sym
  rw [show h+1=h-1+2 by omega]
  apply specialLow
  · intro j u v;rw [show h-1+2=h+1 by omega,(C.sub (by omega : j≤h)).par,top j u (by omega)]
  rw [show h-1+2=h+1 by omega,show h-1+1=h by omega,B.par,f]

theorem firstParity (s : W) (u : 2≤m) :
    P (D.aux m s) ((h+1)*2) = !s 1 := by
  have p := par (f:=D.blk s) (show 0<h+1 by omega) (show 1<m by omega)
  change P (D.aux m s) _ = _
  unfold aux
  rw [show (2:Nat)=1+1 from rfl,p,Nat.mul_one]
  change (P (D.aux m s) _ ^^ _) = _
  rw [(D.init s (by omega)).par,blk,if_neg (show (1:Nat)≠0 by omega),if_pos rfl,altPar,
     ←Bool.xor_assoc,D.pairParity]
  simp
end Data
end DD.Blocks

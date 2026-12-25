import SmallCycles
namespace Literal
open Eight
variable {q : Cube} {P : q.W → Prop} {x y : q.W}

theorem expandPair (g : Good q) (p : Span q.step P x y) (a : Bool)
    (h : q.colour x≠q.colour y) :
    Span (grow q).step (fun z => P z.2.2) (a,a,x) (!a,!a,y) := by
  let C := fun i => xor (xor (q.colour i) (q.colour x)) a
  have j : ∀ i l, q.step i l → (!C i)=C l := by
    intro i l e
    simp only [C,← g.change _ _ e]
    cases q.colour i <;> cases q.colour x <;> cases a <;> rfl
  have u : C x=a := by simp [C]
  have v : (!C y)=a := by
    simp only [C]
    cases b : q.colour x <;> cases d : q.colour y <;> cases a <;> simp_all
  have f := p.double C j
  rw [u,v] at f
  have b := (p.rev g.symm).twice g.symm a
  apply ((f.layer a).add (u:=(!a,a,y)) (.inl ⟨by simp,rfl⟩) (b.layer (!a))
    (by rintro ⟨i,t⟩ ⟨rfl,_⟩ ⟨w,_⟩;simp at w)).as
  rintro ⟨i,z⟩; cases i <;> cases a <;> simp

def rc (q : Cube) (x : q.W) := q.neg (q.rev x)

theorem ordinaryRC (k : Nat) (x : (cube k).W) :
    (cube k).ordinary (rc (cube k) x) ↔ (cube k).ordinary x := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    obtain ⟨a,b,x⟩ := x
    change (grow (cube k)).ordinary (rc (grow (cube k)) (a,b,x)) ↔
      (grow (cube k)).ordinary (a,b,x)
    unfold rc at *
    cases a <;> cases b <;> simp [grow,ih]

theorem rcZero (k : Nat) : rc (cube k) (cube k).zero=(cube k).ones := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext rfl (Prod.ext rfl ih)

theorem rcStep (k : Nat) (x y : (cube k).W) (e : (cube k).step x y) :
    (cube k).step (rc (cube k) x) (rc (cube k) y) := by
  induction k with
  | zero => change (!x)≠(!y); simpa using e
  | succ k ih =>
    obtain ⟨a,b,x⟩ := x
    obtain ⟨c,d,y⟩ := y
    change BitStep (BitStep (cube k).step) (a,b,x) (c,d,y) at e
    simp only [BitStep,Prod.mk.injEq] at e
    rcases e with ⟨u,rfl,rfl⟩|⟨rfl,⟨u,rfl⟩|⟨rfl,u⟩⟩
    · exact .inr ⟨rfl,.inl ⟨by simp [rc,cube,grow,u],rfl⟩⟩
    · exact .inl ⟨by simp [rc,cube,grow,u],rfl⟩
    exact .inr ⟨rfl,.inr ⟨rfl,ih _ _ u⟩⟩

def tip (k : Nat) := embed k false (cube k).ones
def alt (k : Nat) := rc (cube (k+1)) (tip k)
theorem otherTurn (k : Nat) :
    Span (cube (k+1)).step (cube (k+1)).ordinary (cube (k+1)).ones (alt k) := by
  let q := cube (k+1)
  have h : ∀ x, rc q (rc q x)=x := by
    intro x
    simp only [rc,q,(good _).nr,(good _).rr,(Halves.negates _).inv]
  have u : ∀ x y, rc q x=rc q y → x=y :=
    fun x y e => (h x).symm.trans ((congrArg (rc q) e).trans (h y))
  have a := (turn k).image (rc q) u (rcStep _)
  have v : rc q (cube (k+1)).zero=q.ones := rcZero _
  rw [v] at a
  apply a.as
  intro z
  constructor
  · rintro ⟨x,p,rfl⟩
    exact (ordinaryRC _ x).mpr p
  exact fun t => ⟨rc q z,(ordinaryRC _ z).mpr t,(h _).symm⟩

def Split (q : Cube) (x y : q.W) :=
  ∃ P, Span q.step P q.zero q.ones ∧ Span q.step (fun z => ¬P z) x y ∧ q.colour x≠q.colour y

theorem divide (k : Nat) : Split (cube (k+1)) (tip k) (alt k) := by
  induction k with
  | zero =>
    let E := (grow atom).step
    let a := (false,false,false)
    let b := (false,false,true)
    let c := (true,false,true)
    let d := (true,false,false)
    let f := (true,true,false)
    let g := (true,true,true)
    have ab : E a b := .inr ⟨rfl,.inr ⟨rfl,by simp [a,b,atom]⟩⟩
    have bc : E b c := .inl ⟨by simp [b,c],rfl⟩
    have cd : E c d := .inr ⟨rfl,.inr ⟨rfl,by simp [c,d,atom]⟩⟩
    have df : E d f := .inr ⟨rfl,.inl ⟨by simp [d,f],rfl⟩⟩
    have fg : E f g := .inr ⟨rfl,.inr ⟨rfl,by simp [f,g,atom]⟩⟩
    have l := (Span.pt a).add ab (.pt b) (by simp [a,b])
    have m := l.add bc (.pt c) (by simp [a,b,c])
    have o := m.add cd (.pt d) (by simp [a,b,c,d])
    have p := o.add df (.pt f) (by simp [a,b,c,d,f])
    have u := p.add fg (.pt g) (by simp [a,b,c,d,f,g])
    refine ⟨_,u,?_,by simp [tip,alt,rc,embed,cube,grow,atom]⟩
    have t : E (tip 0) (alt 0) :=
      .inr ⟨rfl,.inr ⟨rfl,by simp [tip,alt,rc,embed,cube,grow,atom]⟩⟩
    apply ((Span.pt _).add t (.pt _) (by simp [tip,alt,rc,embed,cube,grow,atom])).as
    rintro ⟨i,j,x⟩
    change Bool at x
    cases i <;> cases j <;> cases x <;> simp [tip,alt,rc,embed,cube,grow,atom,a,b,c,d,f,g]
  | succ k ih =>
    let q := cube (k+1)
    have v := good (k+1)
    obtain ⟨P,h,t,d⟩ := ih
    have u := expandPair v h false (by rw [v.start,v.finish];decide)
    have w := expandPair v t true d
    refine ⟨_,u,w,?_⟩
    change (grow q).colour (true,true,tip k)≠(grow q).colour (false,false,alt k)
    simpa [grow,q] using d

/-- Closed ordinary reversal listing with two or more pairs. -/
theorem loop (k : Nat) : ∃ x y,
    Span (cube (k+2)).step (cube (k+2)).ordinary x y ∧ (cube (k+2)).step y x := by
  let q := cube (k+1)
  have v := good (k+1)
  obtain ⟨P,h,t,_⟩ := divide k
  have a := (((turn k).rev v.symm).layer false).layer false
  have b := (h.layer true).layer false
  have c := ((otherTurn k).layer true).layer true
  have d := ((t.rev v.symm).layer true).layer false
  have ab := a.add (u:=(false,true,q.zero)) (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩) b
    (by rintro ⟨i,j,x⟩ m n;simp_all)
  have abc := ab.add (u:=(true,true,q.ones)) (.inl ⟨by simp,rfl⟩) c
    (by rintro ⟨i,j,x⟩ m n;cases i <;> simp_all)
  have abcd := abc.add (u:=(false,true,alt k)) (.inl ⟨by simp,rfl⟩) d
    (by rintro ⟨i,j,x⟩ m n;cases i <;> cases j <;> simp_all)
  refine ⟨_,_,abcd.as ?_,.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩⟩
  rintro ⟨i,j,x⟩
  change _ ↔ (grow q).ordinary (i,j,x)
  cases i <;> cases j <;> simp [grow,q,Classical.em]

theorem firstLoop : ∃ x y,
    Span (cube 1).step (cube 1).ordinary x y ∧ (cube 1).step y x := by
  have v := turn 0
  exact ⟨_,_,v,.inr ⟨rfl,.inl ⟨by simp [embed,cube,grow,atom],rfl⟩⟩⟩
end Literal

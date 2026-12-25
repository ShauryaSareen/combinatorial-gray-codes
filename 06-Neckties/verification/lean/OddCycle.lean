import Cycles
namespace Literal
open DD Eight
/-- Write the extra bit just left of the middle and fix the middle to zero. -/
def embed : (k : Nat) → Bool → (cube k).W → (cube (k+1)).W
| 0, b, x => (b,x,false)
| k+1, b, (a,c,x) => (a,c,embed k b x)

theorem blank (k : Nat) : embed k false (cube k).zero=(cube (k+1)).zero := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext rfl (Prod.ext rfl ih)
theorem unique (k : Nat) (b c : Bool) (x y : (cube k).W)
    (e : embed k b x=embed k c y) : b=c ∧ x=y := by
  induction k with
  | zero => exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj (Prod.mk.inj e).2).1⟩
  | succ k ih =>
    obtain ⟨a,d,x⟩ := x
    obtain ⟨u,v,y⟩ := y
    have E := Prod.mk.inj e
    have H := Prod.mk.inj E.2
    have h := ih _ _ H.2
    exact ⟨h.1,Prod.ext E.1 (Prod.ext H.1 h.2)⟩
theorem image (k : Nat) (z : (cube (k+1)).W) :
    (∃ b x, z=embed k b x) ↔ (cube (k+1)).mid z=false := by
  induction k with
  | zero =>
    obtain ⟨x,y,z⟩ := z
    simp [embed,cube,grow,atom]
  | succ k ih =>
    obtain ⟨a,c,z⟩ := z
    change (∃ b x, (a,c,z)=embed (k+1) b x) ↔ (cube (k+1)).mid z=false
    rw [← ih z]
    constructor
    · rintro ⟨b,⟨u,v,x⟩,e⟩
      exact ⟨b,x,congrArg (fun y => y.2.2) e⟩
    rintro ⟨b,x,rfl⟩
    exact ⟨b,(a,c,x),rfl⟩

theorem shift (k : Nat) (b c : Bool) (x : (cube k).W) (e : b≠c) :
    (cube (k+1)).step (embed k b x) (embed k c x) := by
  induction k with
  | zero => exact .inl ⟨e,rfl⟩
  | succ k ih =>
    obtain ⟨a,d,x⟩ := x
    exact .inr ⟨rfl,.inr ⟨rfl,ih x⟩⟩

theorem forward (k : Nat) (b : Bool) (x y : (cube k).W) (e : (cube k).step x y) :
    (cube (k+1)).step (embed k b x) (embed k b y) := by
  induction k with
  | zero => exact .inr ⟨rfl,.inl ⟨e,rfl⟩⟩
  | succ k ih =>
    obtain ⟨a,d,x⟩ := x
    obtain ⟨u,v,y⟩ := y
    change BitStep (BitStep (cube k).step) (a,d,x) (u,v,y) at e
    simp only [BitStep,Prod.mk.injEq] at e
    rcases e with ⟨p,rfl,rfl⟩|⟨rfl,⟨p,rfl⟩|⟨rfl,p⟩⟩
    · exact .inl ⟨p,rfl⟩
    · exact .inr ⟨rfl,.inl ⟨p,rfl⟩⟩
    exact .inr ⟨rfl,.inr ⟨rfl,ih _ _ p⟩⟩

theorem straight (k : Nat) :
    Span (cube (k+1)).step (fun z => (cube (k+1)).mid z=false) (cube (k+1)).zero
      (embed k false (cube k).ones) := by
  let q := cube k
  let F := fun x : Bool × q.W => embed k x.1 x.2
  have a := (paths k).anti.double (cube k).colour (good k).change
  rw [(good k).start,(good k).finish,Bool.not_true] at a
  have u : ∀ x y, F x=F y → x=y := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    exact Prod.ext (unique _ _ _ _ _ h).1 (unique _ _ _ _ _ h).2
  have v : ∀ x y, BitStep q.step x y → (cube (k+1)).step (F x) (F y) := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    change b≠c ∧ x=y ∨ b=c ∧ q.step x y at h
    rcases h with ⟨p,rfl⟩|⟨rfl,p⟩
    · exact shift _ _ _ _ p
    exact forward _ _ _ _ p
  rw [← blank k]
  apply (a.image F u v).as
  intro z
  rw [← image]
  simp [F,q]

/-- An ordinary reversal path with a different endpoint. The seed in
left-to-right notation is 000 010 011 111 101 001. -/
theorem turn (k : Nat) :
    Span (cube (k+1)).step (cube (k+1)).ordinary (cube (k+1)).zero
      (embed k false (cube k).ones) := by
  induction k with
  | zero =>
    let E := (grow atom).step
    let a := (false,false,false)
    let b := (false,false,true)
    let c := (false,true,true)
    let d := (true,true,true)
    let f := (true,true,false)
    let g := (false,true,false)
    have ab : E a b := .inr ⟨rfl,.inr ⟨rfl,by simp [a,b,atom]⟩⟩
    have bc : E b c := .inr ⟨rfl,.inl ⟨by simp [b,c],rfl⟩⟩
    have cd : E c d := .inl ⟨by simp [c,d],rfl⟩
    have df : E d f := .inr ⟨rfl,.inr ⟨rfl,by simp [d,f,atom]⟩⟩
    have fg : E f g := .inl ⟨by simp [f,g],rfl⟩
    have p := (Span.pt a).add ab (.pt b) (by simp [a,b])
    have q := p.add bc (.pt c) (by simp [a,b,c])
    have r := q.add cd (.pt d) (by simp [a,b,c,d])
    have s := r.add df (.pt f) (by simp [a,b,c,d,f])
    apply (s.add fg (.pt g) (by simp [a,b,c,d,f,g])).as
    rintro ⟨u,v,w⟩
    change Bool at w
    cases u <;> cases v <;> cases w <;> simp [a,b,c,d,f,g,cube,grow,atom]
  | succ k ih =>
    let q := cube (k+1)
    have a := ((paths (k+1)).ordinary.layer false).layer false
    have b := (((paths (k+1)).anti.rev (good (k+1)).symm).layer true).layer false
    have c := (ih.layer true).layer true
    have ab := a.add (u:=(false,true,q.ones)) (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩) b
      (by rintro ⟨i,j,x⟩ h t;simp_all)
    apply (ab.add (u:=(true,true,q.zero)) (.inl ⟨by simp,rfl⟩) c
      (by rintro ⟨i,j,x⟩ h t;cases i <;> simp_all)).as
    rintro ⟨i,j,x⟩
    change _ ↔ (grow q).ordinary (i,j,x)
    cases i <;> cases j <;> simp [grow,q]

theorem oddClosed (k : Nat) : (strings (2*(k+2)+1)).cyclic := by
  let q := cube (k+1)
  let z := embed k false (cube k).ones
  let b := oddBlock (k+2)
  let e := single (cube (k+2)) b.b Fin.rev b.rev
  apply e.back.closed
  have a := (((turn k).rev (good (k+1)).symm).layer false).layer false
  have d := ((straight k).layer true).layer false
  have g : Span (grow q).step (grow q).both (false,false,z) (false,true,z) := by
    apply (a.add (u:=(false,true,q.zero)) (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩) d
      (by rintro ⟨i,c,x⟩ l r;simp_all)).as
    rintro ⟨i,c,x⟩; cases i <;> cases c <;> simp [grow,q]
  obtain ⟨s,u,f,w⟩ := g.list
  have p : (fun x => x∈s)=(grow q).both := funext fun x => propext (f x)
  have tr : Transversal (fun x => x∈s) (RC (grow q)) := by
    rw [p];exact (good (k+2)).full
  exact ⟨s,_,_,u,tr,w,.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩⟩

theorem allPositive (n : Nat) (big : 5≤n) (rem : n%4≠0) : Cycle n one := by
  by_cases b : n%2=1
  · apply showCycle (by omega)
    rw [show n=2*((n/2-2)+2)+1 by omega]
    exact oddClosed _
  exact cyclicNeckties n (by omega) (by omega)
end Literal

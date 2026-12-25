import Square
namespace Literal
open DD Eight Eight.Halves
/-- Insert a fixed zero after the final coordinate. -/
def tag : (k : Nat) → (cube k).W → Bool × (cube k).W
| 0, x => (x,false)
| k+1, (b,c,x) => (b,c,tag k x)

structure TagData (q : Cube) (f : q.W → Bool × q.W) : Prop where
  zero : f q.zero=(false,q.zero)
  endpt : (f q.ones).1=true ∧ q.step (f q.ones).2 q.ones
  inj : ∀ x y, f x=f y → x=y
  adj : ∀ x y, q.step x y → BitStep q.step (f x) (f y)
  hits : ∀ z, (∃ x, z=f x) ↔ q.mid z.2=false

theorem tags (k : Nat) : TagData (cube k) (tag k) := by
  induction k with
  | zero =>
    change TagData atom (fun x => (x,false))
    constructor <;> simp [atom,BitStep] <;> decide
  | succ k ih =>
    let q := cube k
    change TagData (grow q) (fun z => (z.1,z.2.1,tag k z.2.2))
    constructor
    · exact Prod.ext rfl (Prod.ext rfl ih.zero)
    · exact ⟨rfl,.inr ⟨rfl,.inr ⟨ih.endpt.1,ih.endpt.2⟩⟩⟩
    · rintro ⟨a,b,x⟩ ⟨c,d,y⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (Prod.mk.inj h.2).1 (ih.inj _ _ (Prod.mk.inj h.2).2))
    · rintro ⟨a,b,x⟩ ⟨c,d,y⟩ h
      simp only [grow,BitStep,Prod.mk.injEq] at h
      rcases h with ⟨u,rfl,rfl⟩|⟨rfl,⟨v,rfl⟩|⟨rfl,w⟩⟩
      · exact .inl ⟨u,rfl⟩
      · exact .inr ⟨rfl,.inl ⟨v,rfl⟩⟩
      exact .inr ⟨rfl,.inr ⟨rfl,ih.adj _ _ w⟩⟩
    rintro ⟨a,b,z⟩
    change (∃ x : Bool × Bool × q.W, (a,b,z)=(x.1,x.2.1,tag k x.2.2)) ↔ q.mid z.2=false
    rw [← ih.hits z]
    simp [q]

theorem free (k : Nat) :
    ∃ z, Span (short (cube k).step) (fun x => (cube k).mid x=false) (cube k).zero z ∧
      (cube k).step z (cube k).ones := by
  cases k with
  | zero => exact ⟨false,.pt _,by change false≠true;decide⟩
  | succ k =>
    let q := cube k
    let F := fun x : Bool × q.W => (x.1,tag k x.2)
    have t := tags k
    have v : ∀ x y, F x=F y → x=y :=
      fun x y h => Prod.ext (Prod.mk.inj (show (x.1, tag k x.2)=(y.1,tag k y.2) from h)).1 (t.inj _ _ (congrArg Prod.snd h))
    have j : ∀ x y, BitStep q.step x y → (grow q).step (F x) (F y) := by
      rintro x y (⟨a,b⟩|⟨a,b⟩)
      · exact .inl ⟨a,congrArg (tag k) b⟩
      exact .inr ⟨a,t.adj _ _ b⟩
    have p : ∀ x y, short (BitStep q.step) x y → short (grow q).step (F x) (F y) := by
      rintro x y (a|⟨z,a,b⟩)
      · exact .inl (j _ _ a)
      exact .inr ⟨F z,j _ _ a,j _ _ b⟩
    have u := (twice (paths k).anti).image F v p
    have l : F (false,(cube k).zero)=(grow q).zero := Prod.ext rfl t.zero
    rw [l] at u
    refine ⟨_,u.as ?_,.inr ⟨rfl,.inr ⟨t.endpt.1,t.endpt.2⟩⟩⟩
    rintro ⟨a,b⟩
    change (∃ x, True ∧ (a,b)=F x) ↔ (cube k).mid b.2=false
    rw [← t.hits b]
    simp [F,q]

theorem shortLayer {A : Type} {E : A → A → Prop} {P : A → Prop} {x y : A}
    (p : Span (short E) P x y) (b : Bool) :
    Span (short (BitStep E)) (fun t => t.1=b ∧ P t.2) (b,x) (b,y) := by
  have j : ∀ i j, short E i j → short (BitStep E) (b,i) (b,j) := by
    rintro i j (a|⟨z,a,c⟩)
    · exact .inl (.inr ⟨rfl,a⟩)
    exact .inr ⟨(b,z),.inr ⟨rfl,a⟩,.inr ⟨rfl,c⟩⟩
  apply (p.image (b,·) (by simp) j).as
  rintro ⟨a,i⟩;simp; exact and_comm

theorem oddWide (k : Nat) : (sq (strings (2*(k+1)+1))).cyclic := by
  let q := cube k
  let b := oddBlock (k+1)
  let e := single (cube (k+1)) b.b Fin.rev b.rev
  apply sqMap e.back
  obtain ⟨z,h,t⟩ := free k
  have a := (((paths k).ordinary.rev (good k).symm).layer false).layer false
  have d := shortLayer (shortLayer h true) false
  have g : Span (short (grow q).step) (grow q).both (false,false,q.ones) (false,true,z) := by
    have j : Span (short (grow q).step) (fun x => x.1=false ∧ x.2.1=false ∧ q.ordinary x.2.2)
        (false,false,q.ones) (false,false,q.zero) := by
      apply (a.image (F:=short (grow q).step) id (fun _ _ h => h) (fun _ _ h => .inl h)).as
      intro x; simp [q]
    apply (j.add (u:=(false,true,q.zero)) (.inl (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩)) d
      (by rintro ⟨i,c,x⟩ l r;simp_all)).as
    rintro ⟨i,c,x⟩; cases i <;> cases c <;> simp [grow,q]
  obtain ⟨s,u,f,w⟩ := g.list
  have p : (fun x => x∈s)=(grow q).both := funext fun x => propext (f x)
  have tr : Transversal (fun x => x∈s) (RC (grow q)) := by
    rw [p];exact (good (k+1)).full
  exact ⟨s,_,_,u,tr,w,.inr ⟨(false,false,z),.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩,
    .inr ⟨rfl,.inr ⟨rfl,t⟩⟩⟩⟩
end Literal

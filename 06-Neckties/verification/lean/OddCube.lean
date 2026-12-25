import Span
namespace Eight
structure Cube where
  W : Type
  step : W → W → Prop
  zero : W
  ones : W
  colour : W → Bool
  mid : W → Bool
  rev : W → W
  neg : W → W
  ordinary : W → Prop
  both : W → Prop

def atom : Cube where
  W := Bool
  step := (·≠·)
  zero := false
  ones := true
  colour := id
  mid := id
  rev := id
  neg := (!·)
  ordinary := fun _ => True
  both := (·=false)

/-- Two outer coordinates, followed by the interior in the same representation. -/
def grow (q : Cube) : Cube where
  W := Bool × Bool × q.W
  step := BitStep (BitStep q.step)
  zero := (false,false,q.zero)
  ones := (true,true,q.ones)
  colour := fun (a,b,x) => xor (xor a b) (q.colour x)
  mid := fun z => q.mid z.2.2
  rev := fun (a,b,x) => (b,a,q.rev x)
  neg := fun (a,b,x) => (!a,!b,q.neg x)
  ordinary := fun (a,b,x) => if a=b then q.ordinary x else a=false
  both := fun (a,b,x) => a=false ∧ (if b then q.mid x=false else q.ordinary x)

def cube : Nat → Cube
| 0 => atom
| k+1 => grow (cube k)

def Transversal {A : Type} (S : A → Prop) (rel : A → A → Prop) :=
  (∀ x, ∃ y, S y ∧ rel x y) ∧ (∀ x y, S x → S y → rel x y → x=y)

def R (q : Cube) (x y : q.W) := x=y ∨ q.rev x=y
def RC (q : Cube) (x y : q.W) :=
  R q x y ∨ q.neg x=y ∨ q.neg (q.rev x)=y

structure Good (q : Cube) : Prop where
  symm : ∀ x y, q.step x y → q.step y x
  change : ∀ x y, q.step x y → (!q.colour x)=q.colour y
  start : q.colour q.zero=false
  finish : q.colour q.ones=true
  flip : ∀ x, q.mid (q.neg x)= !q.mid x
  same : ∀ x, q.mid (q.rev x)=q.mid x
  nr : ∀ x, q.rev (q.neg x)=q.neg (q.rev x)
  rr : ∀ x, q.rev (q.rev x)=x
  reg : Transversal q.ordinary (R q)
  full : Transversal q.both (RC q)

variable {q : Cube}

theorem symBit {A : Type} {E : A → A → Prop} (s : ∀ x y, E x y → E y x) :
    ∀ x y, BitStep E x y → BitStep E y x := by
  rintro x y (⟨a,b⟩|⟨a,b⟩)
  · exact .inl ⟨Ne.symm a,b.symm⟩
  · exact .inr ⟨a.symm,s _ _ b⟩

theorem nextGood (h : Good q) : Good (grow q) := by
  constructor
  · exact symBit (symBit h.symm)
  · rintro ⟨a,b,x⟩ ⟨d,e,y⟩ z
    simp only [grow,BitStep,Prod.mk.injEq] at *
    rcases z with ⟨j,rfl,rfl⟩|⟨rfl,(⟨j,rfl⟩|⟨rfl,k⟩)⟩
    · cases a <;> cases d <;> cases b <;> simp_all
    · cases a <;> cases b <;> cases e <;> simp_all
    · have u := h.change x y k
      cases a <;> cases b <;> simp_all
  · simp [grow,h.start]
  · simp [grow,h.finish]
  · exact fun x => h.flip x.2.2
  · exact fun x => h.same x.2.2
  · rintro ⟨a,b,x⟩; simp [grow,h.nr]
  · rintro ⟨a,b,x⟩; simp [grow,h.rr]
  · constructor
    · rintro ⟨a,b,x⟩
      by_cases z : a=b
      · subst b
        obtain ⟨y,u,v⟩ := h.reg.1 x
        exact ⟨(a,a,y),by simp [grow,u],by simpa [R,grow] using v⟩
      cases a <;> cases b <;> simp at z
      · exact ⟨(false,true,x),by simp [grow],.inl rfl⟩
      · exact ⟨(false,true,q.rev x),by simp [grow],.inr rfl⟩
    · rintro ⟨a,b,x⟩ y i j (e|rfl)
      · exact e
      by_cases z : a=b
      · subst b; simp [grow] at i j ⊢
        exact h.reg.2 _ _ i j (.inr rfl)
      cases a <;> cases b <;> simp_all [grow]
  constructor
  · rintro ⟨a,b,x⟩
    cases a <;> cases b
    · obtain ⟨y,u,v⟩ := h.reg.1 x
      exact ⟨(false,false,y),by simp [grow,u],.inl (by simpa [grow,R] using v)⟩
    · cases z : q.mid x
      · exact ⟨(false,true,x),by simp [grow,z],.inl (.inl rfl)⟩
      exact ⟨(false,true,q.neg (q.rev x)),by simp [grow,h.flip,h.same,z],.inr (.inr rfl)⟩
    · cases z : q.mid x
      · exact ⟨(false,true,q.rev x),by simp [grow,h.same,z],.inl (.inr rfl)⟩
      exact ⟨(false,true,q.neg x),by simp [grow,h.flip,z],.inr (.inl rfl)⟩
    · obtain ⟨y,u,v⟩ := h.reg.1 (q.neg x)
      refine ⟨(false,false,y),by simp [grow,u],.inr ?_⟩
      simpa [grow,R,h.nr] using v
  · rintro ⟨a,b,x⟩ y i j ((e|rfl)|rfl|rfl)
    · exact e
    · cases a <;> cases b <;> simp [grow] at i j ⊢
      exact h.reg.2 _ _ i j (.inr rfl)
    · cases a <;> simp [grow] at i j
    · cases a <;> cases b <;> simp [grow,h.flip,h.same] at i j ⊢
      simp_all
theorem good (k : Nat) : Good (cube k) := by
  induction k with
  | zero =>
    change Good atom
    constructor <;> simp [atom,Transversal,RC,R] <;> decide
  | succ k ih => exact nextGood ih
end Eight

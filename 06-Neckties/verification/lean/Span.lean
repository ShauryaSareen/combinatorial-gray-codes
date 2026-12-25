import Surgery
namespace Eight
open DD
variable {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
  {P Q : A → Prop} {x y u v : A}

/-- A path with a specified set of vertices. Every join is disjoint. -/
inductive Span (E : A → A → Prop) : (A → Prop) → A → A → Prop where
| pt (x) : Span E (·=x) x x
| add {P Q x y u v} : Span E P x y → E y u → Span E Q u v →
    (∀ z, P z → Q z → False) → Span E (fun z => P z ∨ Q z) x v

theorem Span.list (p : Span E P x y) :
    ∃ l, l.Nodup ∧ (∀ a, a∈l ↔ P a) ∧ Route E x l y := by
  induction p with
  | pt a => exact ⟨[a],by simp,by simp,.one _⟩
  | add _ e _ d h k =>
    obtain ⟨l,i,g,r⟩ := h
    obtain ⟨m,j,f,s⟩ := k
    refine ⟨l++m,List.nodup_append.mpr ⟨i,j,?_⟩,by simp [g,f],r.join e s⟩
    rintro a b c t rfl
    exact d _ ((g _).mp b) ((f _).mp t)

theorem Span.as (p : Span E P x y) (eq : ∀ a, P a ↔ Q a) : Span E Q x y :=
  (funext fun a => propext (eq a)) ▸ p

theorem Span.rev (p : Span E P x y) (sym : ∀ a b, E a b → E b a) : Span E P y x := by
  induction p with
  | pt => exact .pt _
  | add _ e _ dis h k => exact (k.add (sym _ _ e) h (fun a b c => dis a c b)).as (fun _ => or_comm)

theorem Span.image (p : Span E P x y) (f : A → B) (inj : ∀ a b, f a=f b → a=b)
    (m : ∀ a b, E a b → F (f a) (f b)) :
    Span F (fun b => ∃ a, P a ∧ b=f a) (f x) (f y) := by
  induction p with
  | pt => exact (Span.pt _).as (by simp)
  | add _ e _ d h k =>
    refine (h.add (m _ _ e) k ?_).as ?_
    · rintro a ⟨i,g,rfl⟩ ⟨j,r,z⟩
      exact d i g ((inj _ _ z).symm ▸ r)
    intro a
    constructor
    · rintro (⟨i,g,t⟩|⟨j,g,t⟩)
      · exact ⟨_,.inl g,t⟩
      · exact ⟨_,.inr g,t⟩
    rintro ⟨i,g|g,t⟩
    · exact .inl ⟨_,g,t⟩
    · exact .inr ⟨_,g,t⟩

def BitStep (E : A → A → Prop) (a b : Bool × A) :=
  (a.1 ≠ b.1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ E a.2 b.2)

theorem Span.double (p : Span E P x y) (c : A → Bool)
    (col : ∀ a b, E a b → (!c a)=c b) :
    Span (BitStep E) (fun z => P z.2) (c x,x) (!c y,y) := by
  induction p with
  | pt a =>
    apply ((Span.pt (c a,a)).add (u:=(!c a,a)) (.inl ⟨by simp,rfl⟩)
      (.pt _) (by simp)).as
    rintro ⟨i,b⟩
    cases i <;> cases z : c a <;> simp
  | add _ e _ d h k =>
    exact h.add (.inr ⟨col _ _ e,e⟩) k (fun z => d z.2)
end Eight

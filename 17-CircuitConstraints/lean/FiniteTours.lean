import TwoTours
import Rigidity

namespace TwoTours
open Slot
variable {I : Type}
def Inj {V : Type} (f : V → V) := ∀ x y, f x=f y → x=y

theorem finiteCriterion {V : Type} (L : List V) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (f : V → V) (inj : Inj f) :
    Single f ↔ ∀ x y, Reaches f x y := by
  classical
  apply orbit
  intro x
  let R := L.filter (fun y => decide (Reaches f x y))
  have iffR (y) : y ∈ R ↔ Reaches f x y := by simp [R,full]
  obtain ⟨y,hy,e⟩ := Deletion.onto (nd.filter _) f (fun a _ b _ => inj a b)
    (fun z hz => (iffR _).mpr (.step ((iffR z).mp hz))) x ((iffR x).mpr .refl)
  have shift (z) (p : Reaches f x z) : Reaches f (f x) (f z) := by
    induction p with
    | refl => exact .refl
    | step _ ih => exact .step ih
  exact e ▸ shift _ ((iffR y).mp hy)

theorem involution (X Y : I → Bool) (z : State I) :
    permute X Y (permute X Y z) = z := by
  obtain ⟨i,w⟩ := z
  cases w <;> cases e : X i <;> cases h : Y i <;> simp [permute,e,h]

theorem bothInj (s p : I → I) (ps : ∀ i, p (s i)=i) (sp : ∀ i, s (p i)=i)
    (X Y : I → Bool) :
    Inj (f s ∘ permute X Y) ∧ Inj (g s p ∘ permute X Y) := by
  let preF : State I → State I := fun z => match z with
    | (i,a) => (p i,d)
    | (i,b) => (i,a)
    | (i,c) => (i,b)
    | (i,d) => (i,c)
  let preG : State I → State I := fun z => match z with
    | (i,a) => (p i,d)
    | (i,b) => (s i,a)
    | (i,c) => (p i,b)
    | (i,d) => (i,c)
  have check (T B : State I → State I) (h : ∀ z, B (T z)=z) :
      Inj (T ∘ permute X Y) := by
    intro a b e
    have u := congrArg (fun w => permute X Y (B w)) e
    simpa only [Function.comp_apply,h,involution] using u
  constructor
  · apply check (f s) preF
    rintro ⟨i,w⟩;cases w <;> simp [preF,f,ps]
  · apply check (g s p) preG
    rintro ⟨i,w⟩;cases w <;> simp [preG,g,ps,sp]

theorem simultaneous (s p : I → I) (ps : ∀ i, p (s i)=i) (sp : ∀ i, s (p i)=i)
    (cycle : ∀ i j, Reaches s i j)
    (L : List (State I)) (nd : L.Nodup) (full : ∀ x, x ∈ L) (X Y : I → Bool) :
    ((∀ x y, Reaches (f s ∘ permute X Y) x y) ∧
     (∀ x y, Reaches (g s p ∘ permute X Y) x y)) ↔ X=Y ∧ ∀ i j, X i=X j := by
  have a := bothInj s p ps sp X Y
  rw [←finiteCriterion L nd full _ a.1,←finiteCriterion L nd full _ a.2]
  exact extremal s p ps sp ((orbit s (fun _ => cycle _ _)).mpr cycle) X Y
end TwoTours
#print axioms TwoTours.simultaneous

import Std

/- Section 10. The four slots of an alternating block and a cyclic
successor on the blocks. A single orbit is characterised by constancy
of every two-colouring invariant under the successor. -/
namespace TwoTours
inductive Slot where | a | b | c | d
deriving DecidableEq
open Slot
variable {I : Type}
abbrev State (I : Type) := I × Slot

def Single {V : Type} (f : V → V) := ∀ h : V → Bool, (∀ x, h (f x)=h x) → ∀ x y, h x=h y
inductive Reaches {V : Type} (f : V → V) (x : V) : V → Prop
 | refl : Reaches f x x
 | step {y} : Reaches f x y → Reaches f x (f y)

theorem chain {V : Type} {f : V → V} {z w u : V} (k : Reaches f z w)
    (l : Reaches f w u) : Reaches f z u := by
  induction l with
  | refl => exact k
  | step _ ih => exact .step ih

theorem orbit {V : Type} (f : V → V) (back : ∀ x, Reaches f (f x) x) :
    Single f ↔ ∀ x y, Reaches f x y := by
  classical
  constructor
  · intro s x y
    let h := fun z => decide (Reaches f x z)
    have q (z : V) : h (f z)=h z := by
      simp only [h,decide_eq_decide]
      exact ⟨fun p => chain p (back z),fun p => .step p⟩
    have e := s h q y x
    simpa only [h,show Reaches f x x from .refl,decide_true,decide_eq_true_eq] using e
  · intro r h eq x y
    induction r x y with
    | refl => rfl
    | step _ ih => exact ih.trans (eq _).symm

def permute (X Y : I → Bool) (z : State I) : State I :=
  (z.1, match z.2 with
  | a => if X z.1 then c else a
  | c => if X z.1 then a else c
  | b => if Y z.1 then d else b
  | d => if Y z.1 then b else d)

def f (s : I → I) : State I → State I
  | (i,a) => (i,b)
  | (i,b) => (i,c)
  | (i,c) => (i,d)
  | (i,d) => (s i,a)

def g (s : I → I) (p : I → I) : State I → State I
  | (i,d) => (s i,a)
  | (i,a) => (p i,b)
  | (i,b) => (s i,c)
  | (i,c) => (i,d)

theorem localTour (s : I → I) (cyc : Single s) (X Y : I → Bool) :
    Single (f s ∘ permute X Y) ↔ X=Y := by
  constructor
  · intro good
    funext i
    by_cases e : X i=Y i
    · exact e
    classical
    let h : State I → Bool := fun z => decide (z.1=i) && match z.2 with
      | a => false
      | b => X i
      | c => true
      | d => Y i
    have inv (z) : h ((f s ∘ permute X Y) z)=h z := by
      obtain ⟨j,w⟩ := z
      by_cases same : j=i
      · subst j
        cases hx : X i <;> cases hy : Y i <;> cases w <;> simp_all [h,f,permute]
      · cases w <;> cases xj : X j <;> cases yj : Y j <;> simp [h,f,permute,same,xj,yj]
    have u := good h inv (i,a) (i,c)
    simp [h] at u
  · rintro rfl h hh
    have block (i) : (∀ w, h (i,w)=h (i,a)) ∧ h (s i,a)=h (i,a) := by
      have u := hh (i,a)
      have v := hh (i,b)
      have w := hh (i,c)
      have z := hh (i,d)
      cases e : X i <;> simp [f,permute,e] at u v w z <;>
        constructor
      all_goals first | (intro j;cases j <;> grind) | grind
    rintro ⟨i,w⟩ ⟨j,v⟩
    exact ((block i).1 w).trans ((cyc (fun k => h (k,a)) (fun k => (block k).2) i j).trans
      ((block j).1 v).symm)


def chart (s : I → I) : State I → State I
  | (i,a) => (i,d)
  | (i,b) => (s i,a)
  | (i,c) => (i,b)
  | (i,d) => (s i,c)
def unchart (p : I → I) : State I → State I
  | (i,d) => (i,a)
  | (i,a) => (p i,b)
  | (i,b) => (i,c)
  | (i,c) => (p i,d)

theorem second (s p : I → I) (ps : ∀ i, p (s i)=i) (sp : ∀ i, s (p i)=i)
    (cyc : Single s) (X Y : I → Bool) : Single (g s p ∘ permute X Y) ↔ Y=X ∘ s := by
  have ch (z) : chart s (unchart p z) = z := by
    obtain ⟨i,w⟩ := z; cases w <;> simp [chart,unchart,sp]
  have un (z) : unchart p (chart s z) = z := by
    obtain ⟨i,w⟩ := z; cases w <;> simp [chart,unchart,ps]
  let F := f s ∘ permute Y (X ∘ s)
  let G := g s p ∘ permute X Y
  have trans (z) : G (chart s z) = chart s (F z) := by
    obtain ⟨i,w⟩ := z
    cases w <;> cases e : X (s i) <;> cases h : Y i <;> simp [F,G,f,g,chart,permute,e,h,ps]
  rw [←localTour s cyc]
  constructor
  · intro H h eq x y
    have q (z) : h (unchart p (G z))=h (unchart p z) := by
      conv => lhs;rw [←ch z]
      rw [trans,un];exact eq _
    simpa only [un] using H (fun z => h (unchart p z)) q (chart s x) (chart s y)
  · intro H h eq x y
    have q (z) : h (chart s (F z))=h (chart s z) := by rw [←trans];exact eq _
    simpa only [ch] using H (fun z => h (chart s z)) q (unchart p x) (unchart p y)

theorem extremal (s p : I → I) (ps : ∀ i, p (s i)=i) (sp : ∀ i, s (p i)=i)
    (cyc : Single s) (X Y : I → Bool) :
    (Single (f s ∘ permute X Y) ∧ Single (g s p ∘ permute X Y)) ↔
      X=Y ∧ ∀ i j, X i=X j := by
  rw [localTour s cyc,second s p ps sp cyc]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,cyc X fun i => (congrFun h i).symm⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,funext fun i => h i (s i)⟩

/-- Relative return has two shifts of opposite directions. -/
def difference (s p : I → I) : State I → State I
  | (i,b) => (p i,b)
  | (i,c) => (s i,c)
  | z => z
theorem distanceData (s p : I → I) : g s p = difference s p ∘ f s := by
  funext z
  obtain ⟨i,w⟩ := z; cases w <;> rfl
end TwoTours
#print axioms TwoTours.extremal
#print axioms TwoTours.distanceData

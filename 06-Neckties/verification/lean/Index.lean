import Halves
namespace Eight.Halves
open DD
variable {A : Type} {E : A → A → Prop} {l : List A} {u v : A}
theorem colours (r : Route E u l v) (C : A → Bool)
    (h : ∀ x y, E x y → (!C x)=C y) : (l.length%2=0 ↔ C u≠C v) := by
  induction r with
  | one => simp
  | @join x y z t p q _ e _ a b =>
    have d := h _ _ e
    rw [List.length_append]
    cases hx : C x <;> cases hy : C y <;> cases hz : C z <;> cases ht : C t <;>
      simp [hx,hy,hz,ht] at a b d ⊢ <;> omega

theorem last (r : Route E u l v) : ∃ s, l=s++[v] := by
  induction r with
  | one => exact ⟨[],rfl⟩
  | join _ _ _ _ ih => obtain ⟨s,rfl⟩ := ih;exact ⟨_,by rw [←List.append_assoc]⟩

theorem ix {i j : Nat} (nd : l.Nodup) (a : l[i]?=some u) (b : l[j]?=some u) : i=j := by
  induction l generalizing i j with
  | nil => simp at a
  | cons x l ih =>
    obtain ⟨d,f⟩ := List.nodup_cons.mp nd
    cases i <;> cases j <;> simp at a b ⊢
    · subst x;obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp b
      exact (d (List.getElem_mem h)).elim
    · subst x;obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp a
      exact (d (List.getElem_mem h)).elim
    exact ih f a b

theorem consStep {i : Nat} (w : Walk E l) (a : l[i]?=some u) (b : l[i+1]?=some v) :
    E u v := by
  induction l generalizing i with
  | nil => simp at a
  | cons x l ih =>
    cases i with
    | zero =>
      cases l with
      | nil => simp at b
      | cons y l =>
        simp at a b
        subst x y
        exact w _ _ [] l rfl
    | succ i =>
      exact ih (fun a b g f h => w a b (x::g) f (by simp [h])) (by simpa using a)
        (by simpa using b)

structure Base (q : Cube) (D : Nat) where
  z : Nat → q.W
  fst : z 0=q.zero
  lst : z (D-1)=q.ones
  cover : ∀ x, ∃ i, i<D ∧ z i=x
  inject : ∀ i j, i<D → j<D → z i=z j → i=j
  edge : ∀ i, i+1<D → q.step (z i) (z (i+1))
  pos : 0<D
  even : D%2=0

theorem base (k : Nat) : ∃ D, Nonempty (Base (cube k) D) := by
  let q := cube k
  obtain ⟨l,d,c,r⟩ := (paths k).anti.list
  let z := fun i : Nat => l[i]?.getD q.zero
  have gg : Good q := good k
  have co := (colours r q.colour gg.change).mpr (by rw [gg.start,gg.finish];decide)
  have valid : ∀ i, i<l.length → l[i]?=some (z i) := by
    intro i hi
    simp [z,List.getElem?_eq_getElem hi]
  have f : l[0]?=some q.zero := by obtain ⟨t,h⟩ := r.cons;rw [h];rfl
  have p : 0<l.length := by obtain ⟨t,h⟩ := r.cons;rw [h];simp
  have t : l[l.length-1]?=some q.ones := by
    obtain ⟨t,h⟩ := last r
    rw [h];simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
  refine ⟨l.length,⟨z,?_,?_,?_,?_,?_,p,co⟩⟩
  · exact Option.some.inj ((valid _ p).symm.trans f)
  · exact Option.some.inj ((valid _ (by omega)).symm.trans t)
  · intro x
    obtain ⟨i,j,e⟩ := List.getElem_of_mem ((c x).mpr trivial)
    exact ⟨i,j,Option.some.inj ((valid i j).symm.trans ((List.getElem?_eq_getElem j).trans (congrArg some e)))⟩
  · intro i j a b h
    exact ix d (valid i a) (by rw [h];exact valid j b)
  exact fun i hi => consStep r.walk (valid i (by omega)) (valid _ hi)

structure Negates (q : Cube) : Prop where
  inv : ∀ x, q.neg (q.neg x)=x
  iso : ∀ x y, q.step x y → q.step (q.neg x) (q.neg y)
  zero : q.neg q.zero=q.ones
  ones : q.neg q.ones=q.zero

def more {A : Type} (f : A → A) (x : Bool × A) := (!x.1,f x.2)
theorem isoBit {f : A → A} (h : ∀ x y, E x y → E (f x) (f y)) :
    ∀ x y, BitStep E x y → BitStep E (more f x) (more f y) := by
  rintro x y (⟨a,b⟩|⟨a,b⟩)
  · exact .inl ⟨by simpa [more] using a,congrArg f b⟩
  exact .inr ⟨congrArg Bool.not a,h _ _ b⟩

theorem negates (k : Nat) : Negates (cube k) := by
  induction k with
  | zero => change Negates atom;constructor <;> simp [atom]
  | succ k ih =>
    change Negates (grow (cube k))
    constructor
    · rintro ⟨a,b,x⟩;simp [grow,ih.inv]
    · exact isoBit (isoBit ih.iso)
    · simp [grow,ih.zero]
    simp [grow,ih.ones]
end Eight.Halves

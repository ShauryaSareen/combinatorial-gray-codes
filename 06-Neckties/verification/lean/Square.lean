import Cycles
namespace Literal
open DD Eight Eight.Halves
variable {A : Type} {E F : A → A → Prop}

def short (E : A → A → Prop) (x y : A) :=
  E x y ∨ ∃ z, E x z ∧ E z y
def sq (q : Instance) : Instance := ⟨q.W,short q.edge,q.rel⟩

theorem sqMap {U V : Instance} (e : Iso U V) :
    (sq U).cyclic → (sq V).cyclic := by
  let g : Iso (sq U) (sq V) := by
    refine ⟨e.f,e.inj,e.sur,?_,e.rel⟩
    intro x y
    change short U.edge x y ↔ short V.edge (e.f x) (e.f y)
    apply or_congr (e.adj x y)
    constructor
    · rintro ⟨z,h,k⟩
      exact ⟨e.f z,(e.adj _ _).mp h,(e.adj _ _).mp k⟩
    rintro ⟨z,h,k⟩
    obtain ⟨a,rfl⟩ := e.sur z
    exact ⟨a,(e.adj _ _).mpr h,(e.adj _ _).mpr k⟩
  exact g.closed

theorem monoRoute {x y s} (h : ∀ a b, E a b → F a b) (r : Route E x s y) :
    Route F x s y := by
  induction r with
  | one => exact .one _
  | join _ e _ p q => exact p.join (h _ _ e) q
theorem extendCyclic {R : A → A → Prop} (h : ∀ a b, E a b → F a b)
    (c : Instance.cyclic ⟨A,E,R⟩) : Instance.cyclic ⟨A,F,R⟩ := by
  obtain ⟨s,u,v,d,t,r,a⟩ := c
  exact ⟨s,u,v,d,t,monoRoute h r,h v u a⟩

theorem bitShort (x y : Bool × A) (a : BitStep (short E) x y) :
    short (BitStep E) x y := by
  rcases a with a|⟨e,t|⟨z,h,k⟩⟩
  · exact .inl (.inl a)
  · exact .inl (.inr ⟨e,t⟩)
  exact .inr ⟨(x.1,z),.inr ⟨rfl,h⟩,.inr ⟨e,k⟩⟩

theorem halfShort (x y : A × A) (a : edge (short E) x y) : short (edge E) x y := by
  rcases a with ⟨e,t|⟨z,h,k⟩⟩|⟨e,t|⟨z,h,k⟩⟩
  · exact .inl (.inl ⟨e,t⟩)
  · exact .inr ⟨(x.1,z),.inl ⟨rfl,h⟩,.inl ⟨e,k⟩⟩
  · exact .inl (.inr ⟨e,t⟩)
  exact .inr ⟨(z,x.2),.inr ⟨rfl,h⟩,.inr ⟨e,k⟩⟩

theorem twice {x y : A} {P : A → Prop} (h : Span E P x y) :
    Span (short (BitStep E)) (fun z => P z.2) (false,x) (true,y) := by
  induction h with
  | pt a =>
    apply ((Span.pt (false,a)).add (u:=(true,a)) (.inl (.inl ⟨by simp,rfl⟩))
      (.pt _) (by simp)).as
    rintro ⟨i,b⟩; cases i <;> simp
  | @add _ _ _ b c _ _ e _ dis p q =>
    exact p.add (u:=(false,c)) (.inr ⟨(false,b),.inl ⟨by simp,rfl⟩,.inr ⟨rfl,e⟩⟩) q (fun z => dis z.2)

def two {I : Type} (x y : Bits I) :=
  x ≠ y ∧ ∃ i j, ∀ k, k≠i → k≠j → x k=y k

theorem bound {I : Type} {x y : Bits I} (n : x≠y) (h : short one x y) : two x y := by
  refine ⟨n,?_⟩
  rcases h with ⟨i,_,a⟩|⟨z,⟨i,_,a⟩,⟨j,_,b⟩⟩
  · exact ⟨i,i,fun k p _ => a k p⟩
  exact ⟨i,j,fun k p q => (a k p).trans (b k q)⟩

theorem closeTwo {n : Nat} (big : 3≤n) (c : (sq (strings n)).cyclic) : Cycle n two := by
  obtain ⟨s,b,d,t,u,v,l,r,w,e⟩ := showCycle (E:=short one) big c
  refine ⟨s,b,d,t,u,v,l,r,?_,bound ?_ e⟩
  · intro a z p q h
    apply bound _ (w a z p q h)
    subst s
    exact fun f => (List.nodup_cons.mp (List.nodup_append.mp d).2.1).1 (by simp [f])
  obtain ⟨p,rfl⟩ := List.head?_eq_some_iff.mp l
  obtain ⟨q,h⟩ := List.getLast?_eq_some_iff.mp r
  cases q with
  | nil => simp at h; simp [h.2] at b
  | cons a q =>
    simp at h
    exact fun f => (List.nodup_cons.mp d).1 (by simp [h.2,f])
end Literal

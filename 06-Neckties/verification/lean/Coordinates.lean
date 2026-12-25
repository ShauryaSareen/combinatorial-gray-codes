import Classification
/-! A coordinate dictionary for literal Boolean words. -/
namespace Literal
open Eight Eight.Halves DD
abbrev Bits (I : Type) := I → Bool
def one {I : Type} (x y : Bits I) :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def inv {I : Type} (x : Bits I) : Bits I := fun i => !(x i)
def orbit {I : Type} (r : I → I) (x y : Bits I) :=
  x=y ∨ x ∘ r=y ∨ inv x=y ∨ inv (x ∘ r)=y
def model {I : Type} (r : I → I) : Instance := ⟨Bits I, one, orbit r⟩

structure Iso (A B : Instance) where
  f : A.W → B.W
  inj : ∀ x y, f x=f y → x=y
  sur : ∀ y, ∃ x, f x=y
  adj : ∀ x y, A.edge x y ↔ B.edge (f x) (f y)
  rel : ∀ x y, A.rel x y ↔ B.rel (f x) (f y)
namespace Iso
variable {A B : Instance} (e : Iso A B)
noncomputable def back : Iso B A := by
  let g := fun y => Classical.choose (e.sur y)
  have h : ∀ y, e.f (g y)=y := fun y => Classical.choose_spec (e.sur y)
  refine ⟨g,fun x y a => (h x).symm.trans ((congrArg e.f a).trans (h y)),
    fun x => ⟨e.f x,e.inj _ _ (h _)⟩,?_,?_⟩
  · intro x y; rw [e.adj,h,h]
  · intro x y; rw [e.rel,h,h]

theorem nodup {s : List A.W} (h : s.Nodup) : (s.map e.f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {x y} n a => n (e.inj x y a)))
theorem trans {s : List A.W} (h : Transversal (·∈s) A.rel) :
    Transversal (·∈s.map e.f) B.rel := by
  constructor
  · intro z
    obtain ⟨x,rfl⟩ := e.sur z
    obtain ⟨y,m,r⟩ := h.1 x
    exact ⟨_,List.mem_map.mpr ⟨y,m,rfl⟩,(e.rel x y).mp r⟩
  intro a b p q t
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp p
  obtain ⟨y,n,rfl⟩ := List.mem_map.mp q
  exact congrArg e.f (h.2 x y m n ((e.rel x y).mpr t))
include e in
theorem push : A.path → B.path := by
  rintro ⟨s,d,w,t⟩
  refine ⟨_,e.nodup d,?_,e.trans t⟩
  intro a b u v h
  obtain ⟨l,r,rfl,_,j⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,r,rfl,rfl,j2⟩ := List.map_eq_cons_iff.mp j
  obtain ⟨y,r,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp j2
  exact (e.adj _ _).mp (w _ _ _ _ rfl)

theorem route {x y : A.W} {s} (r : Route A.edge x s y) :
    Route B.edge (e.f x) (s.map e.f) (e.f y) := by
  induction r with
  | one => exact .one _
  | join _ a _ ih jh => rw [List.map_append]; exact ih.join ((e.adj _ _).mp a) jh
include e in
theorem paths : A.path ↔ B.path := ⟨e.push,e.back.push⟩
include e in
theorem closed : A.cyclic → B.cyclic := by
  rintro ⟨s,x,y,d,t,r,a⟩
  exact ⟨_,_,_,e.nodup d,e.trans t,e.route r,(e.adj _ _).mp a⟩
end Iso

structure Block (I W : Type) (T : W → W → Prop) (N : W → W) where
  read : Bits I → W
  inj : ∀ x y, read x=read y → x=y
  sur : ∀ w, ∃ x, read x=w
  adj : ∀ x y, one x y ↔ T (read x) (read y)
  flip : ∀ x, read (inv x)=N (read x)
structure Cut (I L R : Type) where
  l : L → I
  r : R → I
  li : ∀ a b, l a=l b → a=b
  ri : ∀ a b, r a=r b → a=b
  sep : ∀ a b, l a≠r b
  all : ∀ i, (∃ a, l a=i) ∨ ∃ b, r b=i
variable {I L R U V : Type}
namespace Cut
variable (p : Cut I L R)
theorem splitEq (x y : Bits I) (h : x ∘ p.l=y ∘ p.l) (k : x ∘ p.r=y ∘ p.r) : x=y := by
  funext i
  rcases p.all i with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact congrFun h a
  · exact congrFun k a
theorem merge (x : Bits L) (y : Bits R) : ∃ z : Bits I, z ∘ p.l=x ∧ z ∘ p.r=y := by
  classical
  let z : Bits I := fun i => decide ((∃ a, p.l a=i ∧ x a=true) ∨ (∃ b, p.r b=i ∧ y b=true))
  refine ⟨z,?_,?_⟩
  · funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,z,decide_eq_true_eq]
    constructor
    · rintro (⟨a,h,t⟩|⟨a,h,_⟩)
      · exact p.li a i h ▸ t
      · exact False.elim (p.sep _ _ h.symm)
    exact fun a => .inl ⟨i,rfl,a⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,z,decide_eq_true_eq]
  constructor
  · rintro (⟨a,h,_⟩|⟨a,h,t⟩)
    · exact False.elim (p.sep _ _ h)
    · exact p.ri a i h ▸ t
  exact fun a => .inr ⟨i,rfl,a⟩

theorem splitOne (x y : Bits I) :
    one x y ↔ (one (x ∘ p.l) (y ∘ p.l) ∧ x ∘ p.r=y ∘ p.r) ∨
      (x ∘ p.l=y ∘ p.l ∧ one (x ∘ p.r) (y ∘ p.r)) := by
  constructor
  · rintro ⟨i,h,t⟩
    rcases p.all i with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact .inl ⟨⟨a,h,fun b n => t _ (fun e => n (p.li _ _ e))⟩,
        funext fun b => t _ (Ne.symm (p.sep _ _))⟩
    exact .inr ⟨funext fun b => t _ (p.sep _ _),
      ⟨a,h,fun b n => t _ (fun e => n (p.ri _ _ e))⟩⟩
  rintro (⟨⟨a,h,t⟩,k⟩|⟨k,⟨a,h,t⟩⟩)
  · refine ⟨p.l a,h,?_⟩
    intro i n
    rcases p.all i with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact t b (fun e => n (congrArg p.l e))
    exact congrFun k b
  refine ⟨p.r a,h,?_⟩
  intro i n
  rcases p.all i with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact congrFun k b
  exact t b (fun e => n (congrArg p.r e))
end Cut

namespace Block
variable {S : U → U → Prop} {T : V → V → Prop} {M : U → U} {N : V → V}
theorem eq (a : Block I U S M) (x y) : a.read x=a.read y ↔ x=y := ⟨a.inj _ _,congrArg _⟩
def pair (p : Cut I L R) (a : Block L U S M) (b : Block R V T N) :
    Block I (U × V) (fun x y => (S x.1 y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ T x.2 y.2))
      (fun x => (M x.1,N x.2)) where
  read x := (a.read (x ∘ p.l), b.read (x ∘ p.r))
  inj x y h := p.splitEq x y (a.inj _ _ (congrArg Prod.fst h)) (b.inj _ _ (congrArg Prod.snd h))
  sur := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := a.sur u
    obtain ⟨y,rfl⟩ := b.sur v
    obtain ⟨z,h,k⟩ := p.merge x y
    exact ⟨z,by rw [h,k]⟩
  adj x y := by simp only [p.splitOne x y,← a.adj,← b.adj,a.eq,b.eq]
  flip x := Prod.ext (a.flip (x ∘ p.l)) (b.flip (x ∘ p.r))

def bit : Block (Fin 1) Bool (· ≠ ·) (!·) where
  read x := x 0
  inj x y h := funext fun i => by rw [show i=0 by omega]; exact h
  sur b := ⟨fun _ => b,rfl⟩
  adj x y := by
    constructor
    · rintro ⟨i,h,_⟩; rwa [show i=0 by omega] at h
    exact fun h => ⟨0,h,fun j n => by omega⟩
  flip _ := rfl
end Block
end Literal

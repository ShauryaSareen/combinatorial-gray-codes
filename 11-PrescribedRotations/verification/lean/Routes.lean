import Frontier
import Splice
open DD Flux Merge
namespace Universal
variable {V : Type} {A B : List V} {F T : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b u v : V}

/-- A chosen pair of openings can be changed repeatedly, on either side. -/
inductive Rotate (G : V → V → Prop) (q : V → Prop) (T : List (Arc V)) (a u : V) :
    List (Arc V) → V → V → Prop where
  | initial : Rotate G q T a u T a u
  | outside {K i j x y R} : Rotate G q T a u K i j → K.Perm ((x,y)::R) →
      Tied R (j,x) → ¬q x → G j y → Rotate G q T a u ((j,y)::R) i x
  | inside {K i j x y R} : Rotate G q T a u K i j → K.Perm ((x,y)::R) →
      Tied R (i,x) → q x → G i y → Rotate G q T a u ((i,y)::R) x j

theorem Rotate.sound {K i j} (steps : Rotate G q T a u K i j)
    (h : TwoPaths A B G F q T a b u v) : TwoPaths A B G F q K i b j v := by
  induction steps with
  | initial => exact h
  | outside _ pf side ex add ih => exact ih.rotate pf side ex add
  | inside _ pf side yes add ih => exact ih.rotateInside pf side yes add

theorem unreachable {K i j} (opt : Extremal A B G F q) (h : TwoPaths A B G F q T a b u v)
    (steps : Rotate G q T a u K i j) (exit : G i v) : ¬G j b :=
  noSplice opt (steps.sound h) exit

theorem from_single (h : Opening A B G F q T [(u,v)] a b) : TwoPaths A B G F q T a b u v :=
  ⟨⟨h.first,h.last⟩,⟨(h.outer _ List.mem_cons_self).1,(h.outer _ List.mem_cons_self).2.1⟩,
    h.degrees,h.valid,h.keep,h.residue⟩

variable {n r : Nat} {hn : 0<n}
def SpliceRepair (hn : 0<n) (r : Nat) :=
  ∀ A B F q, Spans hn r (A++B) →
    (∀ a∈A, weight a%2=0) → (∀ b∈B, weight b%2=1) → Extremal A B (OrbAdj hn) F q →
    NonemptyOn (A++B) (fun x => ¬q x) →
    ∃ T a b u v, TwoPaths A B (OrbAdj hn) F q T a b u v ∧ OrbAdj hn a v ∧ OrbAdj hn u b

theorem if_splice (lo : 5≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (repair : SpliceRepair hn r) : BandCycle hn r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,B,F,q,sp,ea,ob,ex,w⟩ := reduction lo odd lr hr no
  obtain ⟨T,a,b,u,v,h,g,k⟩ := repair A B F q sp ea ob ex w
  exact noSplice ex h g k
end Universal
#print axioms Universal.unreachable
#print axioms Universal.from_single
#print axioms Universal.if_splice

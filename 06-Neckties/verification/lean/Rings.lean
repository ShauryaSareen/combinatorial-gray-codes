import Channels
namespace Eight.Ring
abbrev V := Bool × Nat × Nat
def ok (D : Nat) (v : V) :=
  (v.2.1 < D ∧ v.2.2 < 2*D) ∨ (v.2.1=D ∧ v.2.2<D)
def row (b : Bool) (r i : Nat) : V := (b,r,i)
/-- Index i means minus i in the cyclic order. The shift is made only
when leaving the last ring of layer one. -/
structure Links (E : V → V → Prop) (D : Nat) : Prop where
  down : ∀ b r i, r%2=0 → r<D → i<2*D →
    E (row b r i) (row b (r+1) (if i+1<2*D then i+1 else 0))
  back : ∀ b r i, r%2=0 → r<D → D≤i → i<2*D →
    E (row b (r+1) i) (row b r i)
  up : ∀ b r i, r%2=0 → r+2<D → i<D →
    E (row b (r+1) i) (row b (r+2) i)
  top : ∀ b i, i<D →
    E (row b (D-1) i) (row b D ((i+b.toNat)%D))
  cross : ∀ b i, i<D → E (row b D i) (row (!b) 0 i)

variable {E : V → V → Prop} {D : Nat} {r : Nat} {b : Bool}
def segment (D : Nat) (b : Bool) (r i : Nat) (v : V) :=
  v.1=b ∧ ((v.2.1=r ∧ i≤v.2.2 ∧ v.2.2<2*D) ∨
   (v.2.1=r+1 ∧ (v.2.2=0 ∨ (i<v.2.2 ∧ v.2.2<2*D))))

theorem wrap (h : Links E D) (even : r%2=0) (lt : r<D)
    (i : Nat) (l : D≤i+1) (u : i<2*D) :
    Span E (segment D b r i) (row b r i) (row b (r+1) 0) := by
  have g := h.down b r i even lt u
  by_cases k : i+1 < 2*D
  · rw [if_pos k] at g
    have a := (Span.pt _).add g (.pt _) (by simp [row])
    have f := wrap h even lt (i+1) (by omega) k
    apply (a.add (h.back b r _ even lt l k) f ?_).as
    · rintro ⟨c,s,j⟩
      simp only [row,segment,Prod.mk.injEq]
      by_cases eq : c=b <;> simp [eq] <;> omega
    rintro v (rfl|rfl) e <;> simp [segment,row] at e <;> omega
  rw [if_neg k] at g
  apply ((Span.pt _).add g (.pt _) (by simp [row])).as
  rintro ⟨c,s,j⟩
  simp only [row,segment,Prod.mk.injEq]
  by_cases eq : c=b <;> simp [eq] <;> omega
termination_by 2*D-i

def piece (D : Nat) (b : Bool) (r i : Nat) (v : V) :=
  if i+1=D then segment D b r i v else
    v=row b r i ∨ v=row b (r+1) (i+1)

theorem single (h : Links E D) (even : r%2=0) (lt : r<D) (b : Bool) :
    Bundle E D (fun v => v.1=b ∧ r≤v.2.1 ∧ v.2.1<r+2 ∧ v.2.2<2*D)
      (row b r) (row b (r+1)) 1 := by
  refine ⟨piece D b r,?_,?_,?_⟩
  · intro i hi
    by_cases z : i+1=D
    · rw [z,Nat.mod_self]
      exact (wrap (b:=b) h even lt i (by omega) (by omega)).as (by simp [piece,z])
    have g := h.down b r i even lt (by omega)
    rw [if_pos (by omega)] at g
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold piece;simp only [if_neg z]
    exact (Span.pt _).add g (.pt _) (by simp [row])
  · rintro ⟨c,s,j⟩
    simp only [piece,segment,row,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,l,u,p⟩
      by_cases f : s=r ∧ j+1<D
      · exact ⟨j,by omega,by rw [if_neg (by omega)];left;exact ⟨rfl,f.1,rfl⟩⟩
      by_cases g : s=r+1 ∧ 0<j ∧ j<D
      · exact ⟨j-1,by omega,by rw [if_neg (by omega)];right;exact ⟨rfl,g.1,by omega⟩⟩
      refine ⟨D-1,by omega,?_⟩
      rw [if_pos (by omega)];exact ⟨rfl,by omega⟩
    rintro ⟨i,hi,g⟩
    split at g
    · exact ⟨g.1,by omega⟩
    rcases g with g|g <;> exact ⟨g.1,by omega⟩
  rintro ⟨c,s,j⟩ i k hi hk g f
  simp only [piece,segment,row,Prod.mk.injEq] at g f
  split at g <;> split at f <;> omega
end Eight.Ring

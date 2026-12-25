import Tour
namespace Eight.Ring
set_option maxHeartbeats 2000000
/-- A signed, unordered pair of positions in a cycle of length 2D. -/
structure Pair where
  sign : Bool
  i : Nat
  j : Nat

def Pair.swap (x : Pair) : Pair := ⟨x.sign,x.j,x.i⟩
def Pair.same (x y : Pair) := x=y ∨ x=y.swap
def Pair.valid (D : Nat) (x : Pair) := x.i<2*D ∧ x.j<2*D
def near (D i j : Nat) := i+1=j ∨ j+1=i ∨ (i+1=2*D ∧ j=0) ∨ (j+1=2*D ∧ i=0)
def basic (D : Nat) (x y : Pair) :=
  (x.sign=y.sign ∧ ((x.i=y.i ∧ near D x.j y.j) ∨ (x.j=y.j ∧ near D x.i y.i))) ∨
  (x.sign≠y.sign ∧ x.i=y.i ∧ (x.j+D=y.j ∨ y.j+D=x.j))
def Pair.move (D : Nat) (x y : Pair) := basic D x y ∨ basic D x y.swap
def other (D i d : Nat) := if d≤i then i-d else 2*D+i-d
def key (D : Nat) (v : V) : Pair := ⟨v.1,v.2.2,other D v.2.2 v.2.1⟩

theorem valid {D : Nat} {v : V} (h : ok D v) : Pair.valid D (key D v) := by
  unfold ok at h;simp only [Pair.valid,key,other];split <;> omega

theorem inj {D : Nat} {v w : V} (f : ok D v) (g : ok D w)
    (e : (key D v).same (key D w)) : v=w := by
  rcases v with ⟨a,r,i⟩;rcases w with ⟨b,d,j⟩
  simp only [ok,Pair.same,Pair.swap,key,other,Pair.mk.injEq,Prod.mk.injEq] at f g e ⊢
  rcases e with h|h
  · refine ⟨h.1,?_⟩; split at h <;> split at h <;> omega
  refine ⟨h.1,?_⟩;split at h <;> split at h <;> omega

theorem covers {D : Nat} (p : Pair) (h : Pair.valid D p) :
    ∃ v, ok D v ∧ (key D v).same p := by
  rcases p with ⟨b,i,j⟩
  simp only [Pair.valid] at h
  by_cases z : j≤i
  · by_cases u : i-j<D
    · refine ⟨(b,i-j,i),.inl ⟨u,h.1⟩,.inl ?_⟩
      simp only [key,other,Pair.mk.injEq,eq_self,true_and];split <;> omega
    refine ⟨(b,2*D+j-i,j),?_,.inr ?_⟩
    · simp only [ok];omega
    simp only [key,other,Pair.swap,Pair.mk.injEq,eq_self,true_and];split <;> omega
  by_cases u : j-i<D
  · refine ⟨(b,j-i,j),.inl ⟨u,h.2⟩,.inr ?_⟩
    simp only [key,other,Pair.swap,Pair.mk.injEq,eq_self,true_and];split <;> omega
  refine ⟨(b,2*D+i-j,i),?_,.inl ?_⟩
  · simp only [ok];omega
  simp only [key,other,Pair.mk.injEq,eq_self,true_and];split <;> omega

def travel (D : Nat) (x y : V) := Pair.move D (key D x) (key D y)

theorem oneBitLinks {D : Nat} (pos : 0<D) : Links (travel D) D := by
  constructor
  · intro b r i _ g h
    left;left;refine ⟨rfl,.inr ⟨?_,?_⟩⟩
    · simp only [key,row,other];(repeat' split) <;> omega
    · simp only [key,row,near];split <;> omega
  · intro b r i _ g l h
    left;left;refine ⟨rfl,.inl ⟨rfl,?_⟩⟩
    simp only [key,row,near,other];(repeat' split) <;> omega
  · intro b r i _ g h
    left;left;refine ⟨rfl,.inl ⟨rfl,?_⟩⟩
    simp only [key,row,near,other];(repeat' split) <;> omega
  · intro b i h
    cases b
    · left;left;refine ⟨rfl,.inl ⟨Nat.mod_eq_of_lt h |>.symm,?_⟩⟩
      simp only [key,row,Bool.toNat_false,Nat.add_zero,Nat.mod_eq_of_lt h,near,other];(repeat' split) <;> omega
    by_cases t : i+1<D
    · left;left;refine ⟨rfl,.inr ⟨?_,Or.inl (Nat.mod_eq_of_lt t).symm⟩⟩
      simp only [key,row,Bool.toNat_true,Nat.mod_eq_of_lt t,other];(repeat' split) <;> omega
    have z : i+1=D := by omega
    right;left;refine ⟨rfl,.inr ?_⟩
    simp only [key,Pair.swap,row,Bool.toNat_true,z,Nat.mod_self,other,near];(repeat' split) <;> omega
  · intro b i h
    left;right;refine ⟨by simp [key,row],rfl,.inr ?_⟩
    simp only [key,row,other];(repeat' split) <;> omega

theorem signedCycle (D : Nat) (pos : 0<D) (ev : D%2=0) :
    ∃ l v, l.Nodup ∧ (∀ x, x∈l ↔ ok D x) ∧ DD.Route (travel D) (row false 0 0) l v ∧
      travel D v (row false 0 0) := ringListing (oneBitLinks pos) pos ev
end Eight.Ring

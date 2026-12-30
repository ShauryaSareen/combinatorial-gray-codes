import Exclusion
namespace Circular
/-- Finite tracks, finite forward offsets and finite words.
The t+1 access is reduced modulo P even when t=P-1. -/
def row {n P : Nat} (hp : 0 < P) (x : Fin P → Bool)
    (a : Fin n → Fin P) (t : Nat) (i : Fin n) :=
  x ⟨(t+(a i).val)%P,Nat.mod_lt _ hp⟩

def Feasible (n P : Nat) :=
  ∃ (hp : 0 < P) (x : Fin P → Bool) (a : Fin n → Fin P),
    (∀ t u : Fin P, row hp x a t.val = row hp x a u.val → t = u) ∧
    (∀ t : Fin P, ∃ i, row hp x a t.val i ≠ row hp x a (t.val+1) i ∧
      ∀ j, row hp x a t.val j ≠ row hp x a (t.val+1) j → j = i)

theorem equivalent (n P : Nat) : Feasible n P ↔ Net.Attains n P := by
  constructor
  · rintro ⟨hp,x,a,inj,step⟩
    let f := fun k => if h : k < P then x ⟨k,h⟩ else false
    let b := fun i => if h : i < n then (a ⟨i,h⟩).val else 0
    have read (i : Fin n) (t : Nat) :
        f ((t+b i.val)%P) = row hp x a t i := by
      simp only [b,f,row,dif_pos i.isLt,dif_pos (Nat.mod_lt _ hp)]
    refine ⟨f,b,hp,?_,?_,?_⟩
    · intro i hi
      simp only [b,dif_pos hi]
      exact (a ⟨i,hi⟩).isLt
    · intro t u ht hu h
      apply congrArg Fin.val (a₁ := (⟨t,ht⟩ : Fin P)) (a₂ := ⟨u,hu⟩)
      apply inj
      funext i
      exact (read i t).symm.trans ((h _ i.isLt).trans (read i u))
    · intro t ht
      obtain ⟨i,flip,unique⟩ := step ⟨t,ht⟩
      refine ⟨i.val,i.isLt,by rw [read,read];exact flip,?_⟩
      intro j hj h
      have e := unique ⟨j,hj⟩
      apply congrArg Fin.val (a₁ := (⟨j,hj⟩ : Fin n)) (a₂ := i)
      apply e
      rw [← read,← read]
      exact h
  · rintro ⟨f,a,hp,hb,inj,step⟩
    let x := fun k : Fin P => f k.val
    let b := fun i : Fin n => (⟨a i.val,hb _ i.isLt⟩ : Fin P)
    refine ⟨hp,x,b,?_,?_⟩
    · intro t u eq
      exact Fin.ext (inj _ _ t.isLt u.isLt (fun i hi => congrFun eq ⟨i,hi⟩))
    · intro t
      obtain ⟨i,hi,flip,unique⟩ := step _ t.isLt
      exact ⟨⟨i,hi⟩,flip,fun j h => Fin.ext (unique _ j.isLt h)⟩

def Maximum (n P : Nat) := Feasible n P ∧ ∀ m, Feasible n m → m ≤ P
theorem finiteOptima : Maximum 15 32760 ∧ Maximum 18 262080 := by
  simp only [Maximum,equivalent]
  exact bothOptimal
end Circular
#print axioms Circular.equivalent
#print axioms Circular.finiteOptima

import Normal
namespace Literal
open Eight DD
variable {n : Nat}

theorem three {A : Type} {x y z : A} {s : List A} (a : x∈s) (b : y∈s) (c : z∈s)
    (p : x≠y) (q : x≠z) (r : y≠z) : 3≤s.length := by
  match s with
  | [] | [_] | [_,_] => simp at a b c <;> grind
  | _::_::_::_ => simp

/-- The first and last bits agree on two of the test orbits.
Only one of these two orbits contains a constant. -/
theorem enough (big : 3≤n) {s : List (Bits (Fin n))}
    (t : Transversal (·∈s) (orbit Fin.rev)) : 3≤s.length := by
  let a : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  let p : Bits (Fin n) := fun k => decide (k=a)
  let q : Bits (Fin n) := fun k => decide (k≠a ∧ k≠a.rev)
  have u : i ≠ a := by simp [a,i]
  have v : i ≠ a.rev := by simp [a,i,Fin.rev,Fin.ext_iff]; omega
  have w : a ≠ a.rev := by simp [a,Fin.rev,Fin.ext_iff]; omega
  have qrev : q ∘ Fin.rev=q := by
    funext k
    have A : k.rev=a ↔ k=a.rev := ⟨fun h => by rw [← h,Fin.rev_rev],fun h => by rw [h,Fin.rev_rev]⟩
    have B : k.rev=a.rev ↔ k=a := ⟨fun h => by simpa using congrArg Fin.rev h,fun h => by rw [h]⟩
    simp only [Function.comp_apply,q,ne_eq,A,B,and_comm]
  obtain ⟨x,hx,tx⟩ := t.1 (fun _ => false)
  obtain ⟨y,hy,ty⟩ := t.1 p
  obtain ⟨z,hz,tz⟩ := t.1 q
  have X : ∀ k, x k=x a := by rcases tx with rfl|rfl|rfl|rfl <;> exact fun _ => rfl
  have Y : y a≠y a.rev := by
    rcases ty with rfl|rfl|rfl|rfl <;> simp [inv,p,Ne.symm w]
  have Z : z a=z a.rev ∧ z i≠z a := by
    unfold orbit at tz; rw [qrev] at tz
    rcases tz with rfl|rfl|rfl|rfl <;> simp [inv,q,u,v]
  exact three hx hy hz (by rintro rfl; exact Y (X _).symm)
    (by rintro rfl; exact Z.2 (X _)) (by rintro rfl; exact Y Z.1)

def Cycle (n : Nat) (E : Bits (Fin n) → Bits (Fin n) → Prop) :=
  ∃ s : List (Fin n → Bool), 3≤s.length ∧ s.Nodup ∧
    Transversal (·∈s) (orbit Fin.rev) ∧
    ∃ u v, s.head?=some u ∧ s.getLast?=some v ∧ Walk E s ∧ E v u

theorem showCycle {E : Bits (Fin n) → Bits (Fin n) → Prop} (big : 3≤n)
    (c : Instance.cyclic ⟨Bits (Fin n), E, orbit Fin.rev⟩) : Cycle n E := by
  obtain ⟨s,u,v,d,t,r,a⟩ := c
  exact ⟨s,enough big t,d,t,u,v,List.head?_eq_some_iff.mpr r.cons,
    List.getLast?_eq_some_iff.mpr (Halves.last r),r.walk,a⟩

theorem cyclicNeckties (n : Nat) (big : 6≤n) (rem : n%4=2) : Cycle n one := by
  obtain ⟨e⟩ := transport n (by omega)
  exact showCycle (by omega) (e.back.closed (Eight.cyclicNeckties n big rem))
end Literal

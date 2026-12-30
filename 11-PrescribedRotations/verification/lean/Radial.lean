import Project
import Check
namespace BandFlow
open DD Flux

/-- Whole-number weights on the lower half of the band. Denominators
are cleared by scaling the earlier rows when attaching one more row. -/
theorem half (n r j : Nat) (lo : r≤j) (hi : 2*j<n) :
    ∃ D : Nat, 0<D ∧ ∃ w : Nat → Nat,
    (∀ i, i<r → w i=0) ∧
    ∀ i, r≤i → i≤j → 0<w i ∧ (n-i)*w i+i*w (i-1)=D := by
  induction j with
  | zero =>
    have : r=0 := by omega
    refine ⟨n,by omega,fun _ => 1,fun _ _ => by omega,?_⟩
    intro i _ h
    simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : r=j+1
    · subst r
      refine ⟨n-(j+1),by omega,fun i => if i=j+1 then 1 else 0,?_,?_⟩
      · intro i h;simp [show i≠j+1 by omega]
      · intro i a b
        have : i=j+1 := by omega
        subst i
        simp
    obtain ⟨D,d,w,h,g⟩ := ih (by omega) (by omega)
    let t := n-(j+1)
    have tp : 0<t := by unfold t;omega
    obtain ⟨k,e⟩ := g j (by omega) (by omega)
    have lt : (j+1)*w j < D := by
      have := Nat.mul_lt_mul_of_pos_right (show j+1<n-j by omega) k
      omega
    let v (i : Nat) := if i=j+1 then D-(j+1)*w j else t*w i
    refine ⟨t*D,Nat.mul_pos tp d,v,?_,?_⟩
    · intro i l
      simp [v,show i≠j+1 by omega,h i l]
    intro i a b
    by_cases ij : i=j+1
    · subst i
      change 0<v (j+1) ∧ t*v (j+1)+(j+1)*v (j+1-1)=t*D
      simp only [v,Nat.add_sub_cancel,if_true,show j≠j+1 by omega,if_false]
      refine ⟨by omega,?_⟩
      rw [Nat.mul_left_comm (j+1) t,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
    obtain ⟨p,q⟩ := g i a (by omega)
    simp only [v,if_neg ij,if_neg (show i-1≠j+1 by omega)]
    refine ⟨Nat.mul_pos tp p,?_⟩
    rw [Nat.mul_left_comm (n-i) t,Nat.mul_left_comm i t,←Nat.mul_add,q]

structure Radial (n r D : Nat) (w : Nat → Nat) : Prop where
  pos : 0<D
  support : ∀ i, 0 < w i ↔ r≤i ∧ i<n-r
  degree : ∀ i, r≤i → i≤n-r → (n-i)*w i+i*w (i-1)=D
  cap : ∀ i, 4*w i ≤ D

theorem radial {n r : Nat} (hn : 7≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n) :
    ∃ D w, Radial n r D w := by
  let m := n/2
  have top : 2*m+1=n := by unfold m;omega
  obtain ⟨D,d,w,h,g⟩ := half n r m (by omega) (by omega)
  let v (i : Nat) := if i≤m then w i else if i<n then w (n-i-1) else 0
  have base (i : Nat) (l : i≤m) : 0<w i ↔ r≤i := by
    constructor
    · intro p
      by_cases q : r≤i
      · exact q
      rw [h i (by omega)] at p;omega
    · intro a; exact (g i a l).1
  have cap (i : Nat) (l : i≤m) : 4*w i ≤ D := by
    by_cases q : r≤i
    · have e := (g i q l).2
      have := Nat.mul_le_mul_right (w i) (show 4≤n-i by omega)
      omega
    rw [h i (by omega)];simp
  refine ⟨D,v,d,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · rw [base i (by omega)];omega
    split
    · rw [base (n-i-1) (by omega)];omega
    omega
  · intro i l u
    by_cases q : i≤m
    · simp only [v,if_pos q,if_pos (show i-1≤m by omega)]
      exact (g i l q).2
    have eq : v (i-1)=w (n-i) := by
      unfold v
      split
      · congr 1;omega
      rw [if_pos (by omega)]
      congr 1;omega
    rw [eq,show v i=w (n-i-1) by unfold v;rw [if_neg q,if_pos (by omega)],Nat.add_comm]
    have e := (g (n-i) (by omega) (by omega)).2
    rwa [show n-(n-i)=i by omega] at e
  · intro i;unfold v;split
    · exact cap _ (by omega)
    split
    · exact cap _ (by omega)
    omega
end BandFlow

import Rows
namespace RowPair
open DD
variable {k p : Nat}

/-- Physical position j is stream position p-1-j. -/
def single (p : Nat) : W := fun j => decide (j%p=p-1)
def doublet (p : Nat) : W := fun j => decide (p-2≤j%p)

theorem zeroPrefix {x : W} (h : ∀ i, i<k → x i=false) :
    value x k=0 ∧ P x k=false := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (fun i l => h i (by omega))
    rw [value,P,u,v,h k (by omega)]
    exact ⟨rfl,rfl⟩

theorem singleValue (l : 1<p) : value (single p) p=1 ∧ P (single p) p=true := by
  cases p with
  | zero => omega
  | succ k =>
    obtain ⟨a,b⟩ := zeroPrefix (x:=single (k+1)) (k:=k) (by
      intro i hi
      simp [single,Nat.mod_eq_of_lt (by omega : i<k+1),show i≠k by omega])
    have v : single (k+1) k=true := by simp [single,Nat.mod_eq_of_lt (by omega : k<k+1)]
    rw [value,P,a,b,v]
    exact ⟨rfl,rfl⟩

theorem doubleValue (l : 1<p) : value (doublet p) p=2 ∧ P (doublet p) p=false := by
  match p with
  | 0 => omega
  | 1 => omega
  | k+2 =>
    obtain ⟨a,b⟩ := zeroPrefix (x:=doublet (k+2)) (k:=k) (by
      intro i hi
      simp [doublet,Nat.mod_eq_of_lt (by omega : i<k+2),show ¬k≤i by omega])
    have v : doublet (k+2) k=true := by simp [doublet,Nat.mod_eq_of_lt (by omega : k<k+2)]
    have u : doublet (k+2) (k+1)=true := by
      simp [doublet,Nat.mod_eq_of_lt (by omega : k+1<k+2)]
    rw [value,value,P,P,a,b,v,u,P,b,v]
    exact ⟨rfl,rfl⟩

theorem positive {x : W} (l : 0<p) (a : Active p x) : 0<value x p := by
  let z : W := fun _ => false
  have u := (zeroPrefix (x:=z) (k:=p) (fun _ _ => rfl)).1
  apply Nat.pos_of_ne_zero
  intro e
  have g := rankUnique a.1 (show Per z p from rfl) l (e.trans u.symm)
  exact a.2 (by rw [g];intro;rfl)

theorem normalized (hp : Prime p) (odd : p%2=1) (i : Nat) :
    Link p (R (single p) i) (R (doublet p) i) := by
  apply equivariant hp
  have l := hp.1
  have t : 0<p := by omega
  have pt : 2<p := by omega
  have a : Active p (single p) := by
    refine ⟨by funext j;simp [R,single,Nat.add_mod_left],?_⟩
    intro c
    have u := c (p-1)
    simp [single,Nat.mod_eq_of_lt (by omega : p-1<p),show 0≠p-1 by omega] at u
  have b : Active p (doublet p) := by
    refine ⟨by funext j;simp [R,doublet,Nat.add_mod_left],?_⟩
    intro c
    have u := c (p-2)
    simp [doublet,Nat.mod_eq_of_lt (by omega : p-2<p),show ¬p-2≤0 by omega] at u
  obtain ⟨vs,ps⟩ := singleValue l
  obtain ⟨vd,pd⟩ := doubleValue l
  refine ⟨a,b,0,?_⟩
  rw [r0,r0]
  refine .inl ⟨ps,t,a.1,b.1,?_,?_,(rank_lt a.1 b.1 t).mp (by omega),?_⟩
  · intro j lt
    have v := (rank_lt (a.1.rot j) a.1 t).mpr lt
    have w := positive t (active_rot t a j)
    omega
  · intro j lt
    have v := (rank_lt (b.1.rot j) b.1 t).mpr lt
    have w := positive t (active_rot t b j)
    have eq := rankUnique (b.1.rot j) a.1 t (by omega)
    have z := b.1.par j
    rw [eq,ps,pd] at z
    contradiction
  intro z per _ lt gt
  have v := (rank_lt a.1 per t).mpr lt
  have w := (rank_lt per b.1 t).mpr gt
  omega
end RowPair
#print axioms RowPair.normalized

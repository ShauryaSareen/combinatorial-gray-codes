import Starts
namespace Coverage

abbrev Seed (k : Nat) := Fin (k+2) → Nat
def Valid (a : Nat) {k : Nat} (x : Seed k) := ∀ i, x i < a

theorem preimage (a k : Nat) (y : Seed k) (hy : Valid a y) :
    Valid a (backward a k y) ∧ forward a k (backward a k y) = y := by
  have h0 := hy 0
  have hp : 0 < a := by omega
  constructor
  · intro i
    unfold backward
    split
    · exact Nat.mod_lt _ hp
    · apply hy
  funext i
  unfold forward
  split
  next h =>
    simp only [backward,if_neg (Nat.succ_ne_zero i.val)]
    exact congrArg y (Fin.ext (by simp))
  next h =>
    have e : i = ⟨k+1,by omega⟩ := Fin.ext (by simp;omega)
    rw [e]
    have hb := hy ⟨k+1,by omega⟩
    have hw : (⟨1-1,by omega⟩ : Fin (k+2)) = 0 := rfl
    simp only [backward,Fin.val_zero,Fin.val_one,if_true,if_false, Nat.one_ne_zero,hw]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hb]

def iter (a k : Nat) (x : Seed k) : Nat → Seed k
  | 0 => x
  | n+1 => forward a k (iter a k x n)

theorem prior (a k : Nat) (y : Seed k) (hy : Valid a y) (d : Nat) :
    ∃ x, Valid a x ∧ iter a k x d = y := by
  induction d generalizing y with
  | zero => exact ⟨y,hy,rfl⟩
  | succ d ih =>
    obtain ⟨v,e⟩ := preimage a k y hy
    obtain ⟨x,hx,ex⟩ := ih _ v
    exact ⟨x,hx,by rw [iter,ex,e]⟩

theorem advance (a k : Nat) (x : Seed k) (s i : Nat) :
    iter a k (iter a k x s) i = iter a k x (s+i) := by
  induction i with
  | zero => rfl
  | succ n ih => rw [iter, ih, Nat.add_succ,iter]

theorem validIter {a k : Nat} {x : Seed k} (hx : Valid a x) (s : Nat) :
    Valid a (iter a k x s) := by
  have := hx 0
  induction s with
  | zero => exact hx
  | succ n ih =>
    intro i
    rw [iter,forward]
    split
    · apply ih
    · exact Nat.mod_lt _ (by omega)

theorem read (a k : Nat) (x : Seed k) (s i : Nat) (hi : i<k+2) :
    iter a k x (s+i) 0 = iter a k x s ⟨i,hi⟩ := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [show s+(i+1)=s+1+i by omega,ih _ (by omega),iter]
    simp only [forward, dif_pos hi]

def Accepted (a k L Q : Nat) (rank : Seed k → Nat) (keep : Nat → Prop) (x : Seed k) :=
  ∃ i, i ≤ Q ∧ keep (i*L) ∧ ∀ j, j ≤ Q*L → keep j →
    rank (iter a k x (i*L)) ≤ rank (iter a k x j) ∧
    (rank (iter a k x (i*L)) = rank (iter a k x j) → i*L ≤ j)

def board (a k L : Nat) (x : Seed k) (t : Fin (k+2+L-1)) :=
  iter a k x t.val 0

/-- Every valid target occurs as an actual window of a selected board.
The alphabet is represented by the numbers below a. A ranking of shorter
blocks can be composed with the prefix map to obtain rank. -/
theorem everyTarget (a k L Q : Nat) (pos : 0 < L)
    (rank : Seed k → Nat) (keep : Nat → Prop) (grid : ∀ i, i ≤ Q → keep (i*L))
    (y : Seed k) (hy : Valid a y) :
    ∃ x, Valid a x ∧ Accepted a k L Q rank keep x ∧
      (∀ j, board a k L x j < a) ∧
      ∃ u : Fin L, ∀ v : Fin (k+2),
        board a k L x ⟨u.val+v.val,by omega⟩ = y v := by
  obtain ⟨z,hz,ez⟩ := prior a k y hy (L-1)
  obtain ⟨s,i,_,hs,hi,g,m⟩ := selected (fun t => rank (iter a k z t)) 0 L Q pos
    (fun _ j => keep j) (fun _ => grid)
  refine ⟨iter a k z s,validIter hz s,⟨i,hi,g,?_⟩,fun j => validIter (validIter hz s) j.val 0,
    ⟨L-1-s,by omega⟩,?_⟩
  · intro j hj h
    rw [advance,advance]
    exact m j hj h
  · intro v
    unfold board
    rw [advance,← Nat.add_assoc,show s+(L-1-s)=L-1 by omega,read _ _ _ _ _ v.isLt,ez]
end Coverage
#print axioms Coverage.everyTarget

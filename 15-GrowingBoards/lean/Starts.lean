import Std
namespace Coverage
/-- An arbitrary integral ranking of blocks, allowing equal ranks. -/
def Winner (r : Nat → Nat) (a t z : Nat) :=
  a ≤ z ∧ z ≤ a+t ∧ ∀ i, a ≤ i → i ≤ a+t →
    r z ≤ r i ∧ (r z = r i → z ≤ i)

theorem leftmost (r : Nat → Nat) (t : Nat) : ∃ z, Winner r 0 t z := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by decide,fun i _ h => by rw [show i = 0 by omega];simp⟩
  | succ t ih =>
    obtain ⟨z,_,bound,m⟩ := ih
    by_cases h : r z ≤ r (t+1)
    · refine ⟨z,by omega,by omega,?_⟩
      intro i lo hi
      by_cases e : i=t+1
      · subst i; exact ⟨h,fun _ => by omega⟩
      exact m i lo (by omega)
    · refine ⟨t+1,by omega,by omega,?_⟩
      intro i lo hi
      by_cases e : i=t+1
      · subst i; simp
      have := (m i lo (by omega)).1
      omega

/-- Every block of L consecutive starts contains a selected start, even
after the deletion of arbitrary test positions outside the candidate grid.
No period or distinct-block assumption is required. -/
theorem selected (r : Nat → Nat) (a L Q : Nat) (pos : 0 < L)
    (keep : Nat → Nat → Prop)
    (grid : ∀ s i, i ≤ Q → keep s (i*L)) :
    ∃ s i, a ≤ s ∧ s < a+L ∧ i ≤ Q ∧ keep s (i*L) ∧
    ∀ j, j ≤ Q*L → keep s j →
      r (s+i*L) ≤ r (s+j) ∧ (r (s+i*L) = r (s+j) → i*L ≤ j) := by
  obtain ⟨z,_,bound,m⟩ := leftmost (fun x => r (a+x)) (Q*L+L-1)
  obtain ⟨d,i,hd,hi,e⟩ : ∃ d i, d < L ∧ i ≤ Q ∧ z = d+i*L := by
    by_cases h : z < Q*L
    · refine ⟨z%L,z/L,Nat.mod_lt _ pos,?_,?_⟩
      · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mpr h)
      · rw [Nat.mul_comm (z/L),Nat.mod_add_div]
    · exact ⟨z-Q*L,Q,by omega,Nat.le_refl _,by omega⟩
  refine ⟨a+d,i,by omega,by omega,hi,grid _ _ hi,?_⟩
  intro j hj _
  have u := m (d+j) (Nat.zero_le _) (by omega)
  dsimp only at u
  rw [Nat.add_assoc a d,← e,Nat.add_assoc a d j]
  exact ⟨u.1,fun h => by have := u.2 h;omega⟩

/-- A target at the last of L successive states lies in one of the selected
boards. Windows are read as functions on Fin k. -/
theorem covered {A : Type} (x : Nat → A) (r : Nat → Nat) (k a L Q : Nat)
    (pos : 0 < L) (keep : Nat → Nat → Prop)
    (grid : ∀ s i, i ≤ Q → keep s (i*L)) :
    ∃ s i u, a ≤ s ∧ s < a+L ∧ u < L ∧ i ≤ Q ∧ keep s (i*L) ∧
      (∀ j, j ≤ Q*L → keep s j →
        r (s+i*L) ≤ r (s+j) ∧ (r (s+i*L) = r (s+j) → i*L ≤ j)) ∧
      (∀ v : Fin k, u+v.val < k+L-1 ∧ x (s+(u+v.val)) = x (a+L-1+v.val)) := by
  obtain ⟨s,i,lo,hi,ih,g,m⟩ := selected r a L Q pos keep grid
  refine ⟨s,i,a+L-1-s,lo,hi,by omega,ih,g,m,?_⟩
  exact fun v => ⟨by omega,congrArg x (by omega)⟩

/-- Inverse for the register update using cyclic addition in a fixed alphabet.
The seed contains k+2 letters, so its second letter exists. -/
def forward (a k : Nat) (x : Fin (k+2) → Nat) (i : Fin (k+2)) : Nat :=
  if h : i.val+1 < k+2 then x ⟨i.val+1,h⟩ else (x 0 + x 1) % a

def backward (a k : Nat) (y : Fin (k+2) → Nat) (i : Fin (k+2)) : Nat :=
  if i.val = 0 then (y ⟨k+1,by omega⟩ + a - y 0) % a else y ⟨i.val-1,by omega⟩

theorem undo (a k : Nat) (x : Fin (k+2) → Nat) (hx : ∀ i, x i < a) :
    backward a k (forward a k x) = x := by
  funext i
  by_cases h : i.val = 0
  · have h0 := hx 0
    have h1 := hx 1
    have hi : i = 0 := Fin.ext h
    subst i
    simp [backward,forward]
    by_cases small : x 0+x 1 < a
    · rw [Nat.mod_eq_of_lt small,show x 0+x 1+a-x 1=x 0+a by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h0]
    · have m : (x 0+x 1)%a=x 0+x 1-a := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [m,show x 0+x 1-a+a-x 1=x 0 by omega,Nat.mod_eq_of_lt h0]
  · simp only [backward,if_neg h,forward,dif_pos (show i.val-1+1<k+2 by omega)]
    exact congrArg x (Fin.ext (by simp;omega))
end Coverage
#print axioms Coverage.selected
#print axioms Coverage.covered
#print axioms Coverage.undo

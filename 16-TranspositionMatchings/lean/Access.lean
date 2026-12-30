import Routing
namespace Routing

/-- Section 6 with L at most u/v and N=n*v. The first pair of
inequalities bounds the two sets outside the component. The last
pair bounds the inaccessible cells inside and outside that component.
All sizes are in cells and all denominators have been cleared. -/
theorem accessBound (N v u z left right a b : Nat)
    (size : 400*v ≤ N) (pos : 0<v) (small : 40*u ≤ N)
    (l : (N-v-2*u)*left ≤ u*z) (r : (N-v-2*u)*right ≤ u*z)
    (ha : (N-2*u)*a ≤ u*(z+left+right))
    (hb : N*b ≤ 2*u*(z+left+right)) : 12*(a+b) ≤ z := by
  let m := N-v-2*u
  let d := N-2*u
  let y := z+left+right
  have p : 0<m*d*N := Nat.mul_pos (Nat.mul_pos (by unfold m;omega) (by unfold d;omega)) (by omega)
  have hy : m*y ≤ (N-v)*z := by
    have eq : N-v = m+2*u := by unfold m;omega
    unfold y
    rw [Nat.mul_add,Nat.mul_add,eq,Nat.add_mul,Nat.mul_assoc 2]
    unfold m;omega
  have h1 : d*N*(a+b) ≤ u*y*(3*N-4*u) := by
    have e : 3*N-4*u=N+2*d := by unfold d;omega
    rw [e,Nat.mul_add (u*y),Nat.mul_add]
    apply Nat.add_le_add
    · rw [Nat.mul_right_comm d N a];exact Nat.mul_le_mul_right N ha
    rw [Nat.mul_assoc d N b]
    exact Nat.le_trans (Nat.mul_le_mul_left d hb) (Nat.le_of_eq (by unfold y;ac_rfl))
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = (12*m)*(d*N*(a+b)) := by ac_rfl
    _ ≤ (12*m)*(u*y*(3*N-4*u)) := Nat.mul_le_mul_left _ h1
    _ = 12*u*(m*y)*(3*N-4*u) := by ac_rfl
    _ ≤ 12*u*((N-v)*z)*(3*N-4*u) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)
    _ = 12*(N-v)*u*(3*N-4*u)*z := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (threshold N v u size small)

/-- A separator must be large under the four numerical estimates and
a strongly connected surviving component. -/
theorem noCut {C H : Type} (N v u k s t z left right a b : Nat)
    (size : 400*v ≤ N) (pos : 0<v) (small : 40*u ≤ N)
    (l : (N-v-2*u)*left ≤ u*z) (r : (N-v-2*u)*right ≤ u*z)
    (ha : (N-2*u)*a ≤ u*(z+left+right))
    (hb : N*b ≤ 2*u*(z+left+right))
    (A B : List H) (ca : k ≤ A.length+s) (cb : k ≤ B.length+t)
    (inside : C → Prop) (starts ends : H → C → Prop)
    (reach : C → C → Prop)
    (connected : ∀ x y, inside x → inside y → reach x y)
    (blocked : H → Bool)
    (accessA : ∀ h ∈ A, blocked h = false → ∃ c, starts h c ∧ inside c)
    (accessB : ∀ h ∈ B, blocked h = false → ∃ c, ends h c ∧ inside c)
    (ba : (A.filter blocked).length ≤ 12*(a+b))
    (bb : (B.filter blocked).length ≤ 12*(a+b))
    (cut : ∀ h ∈ A, ∀ j ∈ B, ∀ x y, starts h x → reach x y → ¬ ends j y) :
    k ≤ s+t+z := by
  apply Nat.le_of_not_lt
  intro bad
  have low := accessBound N v u z left right a b size pos small l r ha hb
  obtain ⟨h,i,j,w,x,y,p,q,e⟩ := survive k s t z bad A B ca cb inside starts ends reach
    connected blocked accessA accessB (Nat.le_trans ba low) (Nat.le_trans bb low)
  exact cut h i j w x y p q e
end Routing
#print axioms Routing.noCut

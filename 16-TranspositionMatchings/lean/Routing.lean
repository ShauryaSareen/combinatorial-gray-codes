import Links
open Round09.C10
namespace Routing
variable {I V C : Type}
def project (part : V → C) (e : I × Bool → V × V) (k : I × Bool) :=
  (part (e k).1,part (e k).2)

/-- V consists of the endpoints of the current nontrivial paths. The partner
is the other end of the same path. Project all candidate links to paths. -/
theorem forestChoices (L : List I) (full : ∀ i, i ∈ L)
    (part : V → C) (other : V → V)
    (pair : ∀ x y, part x = part y ↔ y=x ∨ y=other x)
    (fixed : ∀ x, other x ≠ x)
    (e : I × Bool → V × V)
    (separated : ∀ k, (e k).2 ≠ (e k).1 ∧ (e k).2 ≠ other (e k).1)
    (matching : ∀ x p q, On e p x → On e q x → p=q) :
    ∃ pick : I → Bool, ∀ T : I × Bool → Prop,
      (∀ i b, T (i,b) → b = pick i) → (∃ k, T k) →
      ∃ k x, T k ∧ On e k x ∧ ∀ j, T j → ¬ On e j (other x) := by
  let f := project part e
  have loopless (p) : (f p).1 ≠ (f p).2 := fun h =>
    ((pair _ _).mp h).elim (separated p).1 (separated p).2
  have liftOn (p c) (h : On f p c) : ∃ x, On e p x ∧ part x = c := by
    rcases h with a|a
    · exact ⟨(e p).1,.inl rfl,a⟩
    · exact ⟨(e p).2,.inr rfl,a⟩
  have deg (c p q r) (hp : On f p c) (hq : On f q c) (hr : On f r c) :
      p=q ∨ p=r ∨ q=r := by
    obtain ⟨x,a,hx⟩ := liftOn p c hp
    obtain ⟨y,b,hy⟩ := liftOn q c hq
    obtain ⟨z,d,hz⟩ := liftOn r c hr
    rcases (pair x y).mp (hx.trans hy.symm) with h|h
    · subst y;exact .inl (matching x p q a b)
    rcases (pair x z).mp (hx.trans hz.symm) with h'|h'
    · subst z;exact .inr (.inl (matching x p r a d))
    · subst y;subst z;exact .inr (.inr (matching _ q r b d))
  obtain ⟨pick,leaf⟩ := select L full f loopless deg
  refine ⟨pick,?_⟩
  intro T sub ne
  obtain ⟨c,k,hk,on,_,uniq⟩ := leaf T sub ne
  obtain ⟨x,ex,hx⟩ := liftOn k c on
  refine ⟨k,x,hk,ex,?_⟩
  intro j hj he
  have ho : part (other x) = c := ((pair x _).mpr (Or.inr rfl)).symm.trans hx
  have h : On f j c := by
    rcases he with a|a
    · exact .inl ((congrArg part a).trans ho)
    · exact .inr ((congrArg part a).trans ho)
  have := uniq j hj h
  subst j
  have different := fixed x
  have bad := loopless k
  change part (e k).1 ≠ part (e k).2 at bad
  unfold On at ex he
  grind

/-- Separator contradiction at the end of the routing argument. All sources
and sinks are individual holes. A core is usable if every surviving arrival
in it can reach every surviving departure in it. -/
theorem survive {H : Type} (k s t z : Nat) (small : s+t+z<k)
    (A B : List H) (ca : k ≤ A.length+s) (cb : k ≤ B.length+t)
    (inside : C → Prop) (starts ends : H → C → Prop)
    (reach : C → C → Prop)
    (connected : ∀ x y, inside x → inside y → reach x y)
    (blocked : H → Bool)
    (accessA : ∀ h ∈ A, blocked h = false → ∃ c, starts h c ∧ inside c)
    (accessB : ∀ h ∈ B, blocked h = false → ∃ c, ends h c ∧ inside c)
    (a : (A.filter blocked).length ≤ z) (b : (B.filter blocked).length ≤ z) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ x y, starts u x ∧ reach x y ∧ ends v y := by
  have good (l : List H) (lo : z < l.length) (hi : (l.filter blocked).length ≤ z) :
      ∃ x ∈ l, blocked x = false := by
    apply Classical.byContradiction
    intro bad
    have e : l.filter blocked = l := by
      apply List.filter_eq_self.mpr
      intro x hx
      cases eq : blocked x with
      | true => rfl
      | false => exact False.elim (bad ⟨x,hx,eq⟩)
    rw [e] at hi
    omega
  obtain ⟨u,hu,p⟩ := good A (by omega) a
  obtain ⟨v,hv,q⟩ := good B (by omega) b
  obtain ⟨x,sx,cx⟩ := accessA _ hu p
  obtain ⟨y,sy,cy⟩ := accessB _ hv q
  exact ⟨u,hu,v,hv,x,y,sx,connected x y cx cy,sy⟩
end Routing
#print axioms Routing.forestChoices
#print axioms Routing.survive

namespace Routing
/-- The criterion in section 6 after clearing denominators, for L = u/v
or a rational upper bound. The two margins 379/400 and 38/40 suffice
because 379*38 > 36*400. -/
theorem threshold (N v u : Nat) (large : 400*v ≤ N) (small : 40*u ≤ N) :
    12*(N-v)*u*(3*N-4*u) ≤ (N-v-2*u)*(N-2*u)*N := by
  have lo : 379*N ≤ 400*(N-v-2*u) := by omega
  have hi : 38*N ≤ 40*(N-2*u) := by omega
  have left : 40*(12*(N-v)*u*(3*N-4*u)) ≤ 36*N*N*N := by
    calc
      _ = 12*(N-v)*(40*u)*(3*N-4*u) := by ac_rfl
      _ ≤ 12*N*N*(3*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) small) (by omega)
      _ = (12*3)*N*N*N := by ac_rfl
      _ = _ := rfl
  have right := Nat.mul_le_mul_right N (Nat.mul_le_mul lo hi)
  rw [show 379*N*(38*N)*N = 14402*(N*N*N) by
        change 379*N*(38*N)*N = (379*38)*(N*N*N);ac_rfl,
      show 400*(N-v-2*u)*(40*(N-2*u))*N = 16000*((N-v-2*u)*(N-2*u)*N) by
        change 400*(N-v-2*u)*(40*(N-2*u))*N = (400*40)*((N-v-2*u)*(N-2*u)*N);ac_rfl] at right
  rw [show 36*N*N*N = 36*(N*N*N) by ac_rfl] at left
  omega
end Routing
#print axioms Routing.threshold

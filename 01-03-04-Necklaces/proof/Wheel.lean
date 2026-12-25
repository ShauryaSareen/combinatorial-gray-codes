import Route

/-! A rotation generator of odd order acting freely on positions. The action may
have several orbits. Subgroups are constructed by the least positive fixing shift.
The separation argument uses the commuting shifts directly, without factoring n. -/
namespace W1
variable {n : Nat}
abbrev W (n : Nat) := Fin n → Nat
def U (n : Nat) (_ : Fin n) := True
def K (a : Nat) : W n := fun _ => a
def Valid (A : Fin n → Prop) (q : Nat) (x : W n) :=
  ∀ i, x i ≤ q ∧ (x i ≠ 0 → A i)
def Up (x y : W n) := ∃ i, y i=x i+1 ∧ ∀ j, j≠i → x j=y j
def Step (x y : W n) := Up x y ∨ Up y x
def Flat (x : W n) := ∀ i j, x i=x j
def Rise (x y : W n) := Step x y ∧ (Flat x ∨ Flat y → Up x y)

structure Wheel (n : Nat) where
  h : Nat
  odd : h%2=1
  p : Nat → Fin n → Fin n
  zero : ∀ i, p 0 i=i
  add : ∀ a b i, p (a+b) i=p a (p b i)
  free : ∀ a b i, p a i=p b i ↔ a%h=b%h

def full (hn : 0<n) (o : n%2=1) : Wheel n where
  h := n
  odd := o
  p a i := ⟨(a+i.val)%n,Nat.mod_lt _ hn⟩
  zero i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  add a b i := Fin.ext (by simp [Nat.add_mod_mod,Nat.add_assoc])
  free a b i := by
    change ((⟨_,_⟩ : Fin n) = ⟨_,_⟩) ↔ _
    rw [Fin.ext_iff]
    change (a+i.val)%n=(b+i.val)%n ↔ _
    constructor
    · intro e
      have f := congrArg (fun z => (z+(n-i.val))%n) e
      simpa [Nat.mod_add_mod,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt i.isLt),Nat.add_mod_right] using f
    intro e
    rw [←Nat.mod_add_mod, e, Nat.mod_add_mod]

namespace Wheel
variable (G : Wheel n)
def R (x y : W n) := ∃ a, ∀ i, x i=y (G.p a i)
def Fix (x : W n) (a : Nat) := ∀ i, x (G.p a i)=x i
def Static (x : W n) := ∀ a, G.Fix x a
def Stable (A : Fin n → Prop) := ∀ a i, A (G.p a i) ↔ A i
def Orb (i j : Fin n) := ∃ a, G.p a i=j
def Corner (A : Fin n → Prop) (q : Nat) (x : W n) :=
  Valid A q x ∧ G.Static x ∧ ∀ i, x i=0 ∨ x i=q
theorem pos : 0<G.h := by have := G.odd; omega
theorem rflR (x) : G.R x x := ⟨0,by simp [G.zero]⟩
theorem cancel (a i) : G.p (G.h-a%G.h) (G.p a i)=i := by
  rw [←G.add]
  apply Eq.trans _ (G.zero i)
  apply (G.free _ _ _).mpr
  rw [←Nat.add_mod_mod,Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ G.pos)),Nat.mod_self,Nat.zero_mod]
theorem inj (a) {i j} (e : G.p a i=G.p a j) : i=j := by
  rw [←G.cancel a i,←G.cancel a j,e]
theorem sym {x y} (e : G.R x y) : G.R y x := by
  obtain ⟨a,g⟩ := e
  exact ⟨G.h-a%G.h,fun i => by rw [g,←G.add,Nat.add_comm,G.add,G.cancel]⟩
theorem trans {x y z} (e : G.R x y) (f : G.R y z) : G.R x z := by
  obtain ⟨a,g⟩ := e
  obtain ⟨b,k⟩ := f
  exact ⟨b+a,fun i => by rw [g,k,G.add]⟩
theorem orb (i) : G.Orb i i := ⟨0,G.zero i⟩
theorem stable (i) : G.Stable (G.Orb i) := by
  intro a j
  constructor
  · rintro ⟨b,e⟩
    exact ⟨G.h-a%G.h+b,by rw [G.add,e,G.cancel]⟩
  rintro ⟨b,rfl⟩
  exact ⟨a+b,G.add _ _ _⟩

theorem sub (x : W n) : ∃ H : Wheel n,
    (∀ a, ∃ b, G.Fix x b ∧ H.p a=G.p b) ∧
    (∀ b, G.Fix x b → ∃ a, H.p a=G.p b) := by
  have least : ∀ k, 0<k → G.Fix x k → ∃ d, 0<d ∧ G.Fix x d ∧ ∀ j, 0<j → G.Fix x j → d≤j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro h f
      by_cases c : ∃ j, 0<j ∧ G.Fix x j ∧ j<k
      · obtain ⟨j,w,t,r⟩ := c; exact ih _ r w t
      exact ⟨k,h,f,fun j w t => Nat.le_of_not_lt (fun r => c ⟨j,w,t,r⟩)⟩
  have z : G.Fix x G.h := fun i => by
    rw [(G.free G.h 0 i).mpr (by simp),G.zero]
  obtain ⟨d,dp,df,dm⟩ := least G.h G.pos z
  have mult : ∀ a, G.Fix x (d*a) := by
    intro a
    induction a with
    | zero => intro i; simp [G.zero]
    | succ a ih => intro i; rw [Nat.mul_succ,G.add,ih,df]
  have div : ∀ b, G.Fix x b → d ∣ b := by
    intro b f
    apply Nat.dvd_of_mod_eq_zero
    have r : G.Fix x (b%d) := by
      intro i
      rw [←mult (b/d) (G.p _ i),←G.add,Nat.add_comm,Nat.mod_add_div,f]
    have := Nat.mod_lt b dp
    exact Nat.eq_zero_of_not_pos (fun l => (Nat.not_le_of_gt this) (dm _ l r))
  obtain ⟨m,e⟩ := div _ z
  have odd : m%2=1 := by
    have t := G.odd
    rw [e,Nat.mul_mod] at t
    by_cases h : m%2=0
    · simp [h] at t
    omega
  refine ⟨⟨m,odd,fun a => G.p (d*a),fun i => by simp [G.zero],fun a b i => by simp only [Nat.mul_add,G.add],?_⟩,
    fun a => ⟨_,mult a,rfl⟩,?_⟩
  · intro a b i
    simp only [G.free,e,Nat.mul_mod_mul_left]
    exact ⟨Nat.mul_left_cancel dp,congrArg (d*·)⟩
  · intro b t
    obtain ⟨a,rfl⟩ := div b t
    exact ⟨a,rfl⟩

/-- Neighbouring coarse words have disjoint nontrivial stabilizers. -/
def FreeAt (x : W n) := ∀ a, G.Fix x a → ∀ i, G.p a i=i

theorem sep {x y : W n} (i) (ne : x i≠y i) (ok : ∀ j, j≠i → x j=y j) :
    G.FreeAt x ∨ G.FreeAt y := by
  by_cases hx : G.FreeAt x
  · exact .inl hx
  right
  have get : ∃ a, G.Fix x a ∧ G.p a i≠i := by
    apply Classical.byContradiction
    intro c
    apply hx
    intro a f j
    have e : G.p a i=i := Classical.byContradiction (fun w => c ⟨a,f,w⟩)
    exact ((G.free a 0 j).mpr ((G.free a 0 i).mp (e.trans (G.zero i).symm))).trans (G.zero j)
  obtain ⟨a,f,r⟩ := get
  intro b g j
  have z : G.p b i=i := by
    apply Classical.byContradiction
    intro t
    apply ne
    have comm : G.p b (G.p a i)=G.p a (G.p b i) := by rw [←G.add,Nat.add_comm,G.add]
    by_cases u : G.p b (G.p a i)=i
    · exact ((f i).symm.trans (ok _ r)).trans ((g _).symm.trans (congrArg y u))
    calc
      _ = y (G.p a i) := (f i).symm.trans (ok _ r)
      _ = x (G.p b (G.p a i)) := (g _).symm.trans (ok _ u).symm
      _ = _ := by rw [comm,f,ok _ t,g]
  exact ((G.free b 0 j).mpr ((G.free b 0 i).mp (z.trans (G.zero i).symm))).trans (G.zero j)
end Wheel
end W1

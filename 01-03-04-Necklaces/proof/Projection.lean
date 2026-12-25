import BinaryBridge

/-! A frame records the coarse projection, the lowest digit in each part and
which parts have variable residuals. A Port is a corner fixed by the stabilizer. -/
namespace W1
open Classical
variable {n q c d : Nat} {x y z t : W n}
abbrev V (n q : Nat) := Valid (U n) q

structure Frame (c q d : Nat) where
  line : Nat → Nat
  read : Nat → Nat
  on : Nat → Prop
  project : ∀ k, k≤d → read k ≤ c
  enc : ∀ k r, k≤c → r≤q → (r≠0 → on k) → r+line k≤d ∧ read (r+line k)=k
  dec : ∀ u, u≤d → u-line (read u)≤q ∧ (u-line (read u)≠0 → on (read u)) ∧ u-line (read u)+line (read u)=u

def Port (G : Wheel n) (A : Fin n → Prop) (x z : W n) (q : Nat) :=
  Valid A q z ∧ (∀ a, G.Fix x a → G.Fix z a) ∧ ∀ i, z i=0 ∨ z i=q

theorem Port.zero (G : Wheel n) (A x q) : Port G A x (K 0) q :=
  ⟨fun _ => by simp [K],fun _ _ _ => rfl,fun _ => .inl rfl⟩
theorem Port.top (G : Wheel n) (x q) : Port G (U n) x (K q) q :=
  ⟨fun _ => ⟨Nat.le_refl _,fun _ => trivial⟩,fun _ _ _ => rfl,fun _ => .inr rfl⟩

theorem Port.extreme {A : Fin n → Prop} {h : 0<n} {o : n%2=1}
    (p : Port (full h o) A x z q) (f : Flat x) : z=K 0 ∨ z=K q := by
  let i : Fin n := ⟨0,h⟩
  have const : z=K (z i) := by
    funext j
    obtain ⟨b,rfl⟩ := transFull h o i j
    exact p.2.1 b (fun _ => f _ _) i
  rcases p.2.2 i with e|e
  · exact .inl (by rwa [e] at const)
  exact .inr (by rwa [e] at const)

theorem Port.pick {G : Wheel n} {A : Fin n → Prop}
    (d : ∀ a, G.Fix x a → ∀ i, A (G.p a i) ↔ A i) (i) (v : A i)
    (o : q%2=1) (p : Nat) :
    ∃ z, Port G A x z q ∧ wt z%2=p%2 := by
  obtain ⟨H,inc,sur⟩ := G.sub x
  have a : H.Stable A := by
    intro b j;obtain ⟨k,f,e⟩ := inc b;rw [e];exact d _ f j
  obtain ⟨w,t,e⟩ := H.par a _ v o p
  refine ⟨w,⟨t.1,?_,t.2.2⟩,e⟩
  intro b g j
  obtain ⟨k,u⟩ := sur b g
  rw [←u];exact t.2.1 _ _

theorem oddK (o : n%2=1) (p : q%2=1) : wt (n:=n) (K q)%2=1 := by
  rw [wtK,Nat.mul_mod,o,p]

namespace Frame
variable (F : Frame c q d)
def coarse (w : W n) : W n := fun i => F.read (w i)
def active (x : W n) (i) := F.on (x i)
def make (x z : W n) : W n := plus z (fun i => F.line (x i))
theorem val (v : V n c x) (r : Valid (F.active x) q z) :
    V n d (F.make x z) ∧ F.coarse (F.make x z)=x := by
  have t := fun i => F.enc _ _ (v i).1 (r i).1 (r i).2
  exact ⟨fun i => ⟨(t i).1,fun _ => trivial⟩,funext (fun i => (t i).2)⟩
theorem projectV (v : V n d x) : V n c (F.coarse x) :=
  fun i => ⟨F.project _ (v i).1,fun _ => trivial⟩
theorem flat (w : W n) (f : Flat w) : Flat (F.coarse w) := fun i j => congrArg F.read (f i j)
theorem force {w} (v : V n c x) (r : Valid (F.active x) q w) (e : Flat (F.make x w)) : Flat x := by
  have := F.flat _ e; rwa [(F.val v r).2] at this

theorem fib (h : 0<n) (o : n%2=1) (v : V n c x) (b : OddPath q) (p : q%2=1)
    (s : Port (full h o) (F.active x) x z q) (e : Port (full h o) (F.active x) x t q)
    (diff : wt z%2≠wt t%2)
    (f : Flat x → z=K 0 ∧ t=K q ∧ ∀ i, F.active x i) :
    Tour (fun w => V n d w ∧ F.coarse w=x) (full h o).R Rise (F.make x z) (F.make x t) := by
  let G := full h o
  obtain ⟨H,inc,sur⟩ := G.sub x
  have static : ∀ a i, x (H.p a i)=x i := by
    intro a i;obtain ⟨k,l,r⟩ := inc a;rw [r];exact l i
  have st : H.Stable (F.active x) := by intro a i;simp [active,static]
  have corn : ∀ y, Port G (F.active x) x y q → H.Corner (F.active x) q y := by
    intro y g
    refine ⟨g.1,?_,g.2.2⟩
    intro a i;obtain ⟨k,l,r⟩ := inc a;rw [r];exact g.2.1 k l i
  let E := fun u w : W n => Step u w ∧ (Flat x → Rise u w)
  have tr : Tour (Valid (F.active x) q) H.R E z t := by
    by_cases a : Flat x
    · obtain ⟨r,u,m⟩ := f a
      have eq : H.R=G.R := by
        funext w w'
        apply propext
        constructor
        · rintro ⟨k,g⟩
          obtain ⟨l,_,e⟩ := inc k
          rw [e] at g;exact ⟨l,g⟩
        rintro ⟨k,g⟩
        obtain ⟨l,e⟩ := sur k (fun _ => a _ _)
        rw [←e] at g;exact ⟨l,g⟩
      have all : F.active x=U n := funext (fun i => propext ⟨fun _ => trivial,fun _ => m i⟩)
      rw [r,u,eq,all]
      exact (b h o).weak (fun _ _ h => ⟨h.1,fun _ => h⟩)
    exact (H.corners b p st (corn _ s) (corn _ e) diff).weak (fun _ _ h => ⟨h,fun g => (a g).elim⟩)
  apply tr.map (F.make x) (fun _ => F.val v)
  · rintro w y vw vy ⟨a,r⟩
    have fx : G.Fix x a := by
      intro i
      calc
        _ = F.coarse (F.make x y) (G.p a i) := by rw [(F.val v vy).2]
        _ = F.coarse (F.make x w) i := congrArg F.read (r i).symm
        _ = _ := by rw [(F.val v vw).2]
    obtain ⟨k,g⟩ := sur a fx
    refine ⟨k,?_⟩
    intro i
    have := r i
    change w i+F.line (x i)=y (G.p a i)+F.line (x (G.p a i)) at this
    rw [g];rw [fx] at this;omega
  · intro w y vw vy edge
    refine ⟨edge.1.plusR _,?_⟩
    intro flat
    have fx := flat.elim (F.force v vw) (F.force v vy)
    have aux : ∀ j, Flat (F.make x j) → Flat j := by
      intro u a i j
      have z := a i j
      simp only [make,plus,fx i j] at z;omega
    exact ((edge.2 fx).2 (flat.imp (aux w) (aux y))).plusR _
  rintro w ⟨a,rfl⟩
  let u := fun i => w i-F.line (F.read (w i))
  have g := fun i => F.dec _ (a i).1
  refine ⟨u,fun i => ⟨(g i).1,(g i).2.1⟩,?_⟩
  rintro y _ ⟨k,r⟩
  obtain ⟨l,d,e⟩ := inc k
  refine ⟨l,?_⟩
  intro i
  change w i=y (G.p l i)+F.line (F.coarse w (G.p l i))
  rw [d,←e,←r]
  exact (g i).2.2.symm

theorem lift {E} {s t : W n}
    (h : 0<n) (o : n%2=1)
    (base : Tour (V n c) (full h o).R E s t)
    (In Out : W n → W n → Prop)
    (first : In s (K 0)) (last : Out t (K d))
    (mid : ∀ x y, V n c x → V n c y → E x y → ∃ u v, Out x u ∧ In y v ∧ Rise u v)
    (inside : ∀ x u v, V n c x → In x u → Out x v →
      Tour (fun w => V n d w ∧ F.coarse w=x) (full h o).R Rise u v) :
    Tour (V n d) (full h o).R Rise (K 0) (K d) := by
  apply base.expand F.coarse In Out (fun _ => F.projectV) _ _ first last mid inside
  · rintro x y _ _ ⟨a,g⟩
    exact ⟨a,fun i => congrArg F.read (g i)⟩
  exact fun x y v _ => (full h o).align (A:=U n) (fun _ _ => Iff.rfl) (f:=F.coarse) (fun _ _ _ => rfl) x y v
end Frame
end W1

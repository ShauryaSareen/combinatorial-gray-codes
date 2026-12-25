import Weight

/-! Read one orbit as a cyclic list of length G.h. Outside that orbit all values
are zero. The block theorem transports ordinary paths and proves exact coverage. -/
namespace W1
open Classical
noncomputable section
variable {n q : Nat} {A : Fin n → Prop} {x y : W n}
def OddPath (q : Nat) := ∀ {m} (h : 0<m) (o : m%2=1),
    Tour (Valid (U m) q) (full h o).R Rise (K 0) (K q)
theorem Tour.weak {I : Type} {E D R : I → I → Prop} {V s t}
    (h : Tour V R E s t) (f : ∀ x y, E x y → D x y) : Tour V R D s t := by
  obtain ⟨l,r,v,p,c⟩ := h
  refine ⟨l,?_,v,p,c⟩
  clear v p c
  induction r with
  | one => exact .one _
  | cons e _ ih => exact .cons (f _ _ e) ih

def cut (A : Fin n → Prop) (x : W n) : W n := fun i => if A i then x i else 0
def plus (x y : W n) : W n := fun i => x i+y i

theorem Up.plusR (h : Up x y) (z : W n) : Up (plus x z) (plus y z) := by
  obtain ⟨i,g,t⟩ := h
  exact ⟨i,by unfold plus; omega,fun j e => by simp [plus,t j e]⟩
theorem Step.plusR (h : Step x y) (z : W n) : Step (plus x z) (plus y z) :=
  h.imp (fun e => e.plusR z) (fun e => e.plusR z)
theorem plusComm (x y : W n) : plus x y=plus y x := funext (fun _ => Nat.add_comm _ _)
theorem wPlus (x y : W n) : wt (plus x y)=wt x+wt y := wtAdd x y

theorem Wheel.align (G : Wheel n) (a : G.Stable A) {f : W n → W n}
    (eq : ∀ w b i, f (fun j => w (G.p b j)) i=f w (G.p b i))
    (w z) (v : Valid A q w) (r : G.R (f w) z) :
    ∃ u, Valid A q u ∧ f u=z ∧ ∀ y, G.R u y → G.R w y := by
  obtain ⟨b,d⟩ := G.sym r
  refine ⟨fun j => w (G.p b j),fun i => ⟨(v _).1, fun h => (a b i).mp ((v _).2 h)⟩,
    funext (fun i => (eq _ b i).trans (d i).symm),fun _ h => G.trans (G.sym ⟨b,fun _ => rfl⟩) h⟩

theorem Wheel.block (G : Wheel n) (i) (b : OddPath q) :
    Tour (Valid (G.Orb i) q) G.R Step (K 0) (mark (G.Orb i) q) := by
  let D := full G.pos G.odd
  let f := fun j : Fin G.h => G.p j.val i
  have inj : ∀ a b, f a=f b → a=b := by
    intro a b e
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using (G.free _ _ i).mp e
  have mv : ∀ a j, f (D.p a j)=G.p a (f j) := by
    intro a j
    change G.p ((a+j.val)%G.h) i=G.p a (G.p _ i)
    rw [←G.add,G.free,Nat.mod_mod]
  have pick : ∀ j, G.Orb i j → ∃ a, f a=j := by
    rintro j ⟨a,rfl⟩
    exact ⟨⟨a%G.h,Nat.mod_lt a G.pos⟩,(G.free _ _ i).mpr (Nat.mod_mod _ _)⟩
  let g := fun (x : W G.h) (j : Fin n) => if h : G.Orb i j then x (choose (pick j h)) else 0
  have hit : ∀ x j, g x (f j)=x j := by
    intro x j
    have a : G.Orb i (f j) := ⟨_,rfl⟩
    simp only [g,dif_pos a,inj _ j (choose_spec (pick _ a))]
  have miss : ∀ x j, ¬G.Orb i j → g x j=0 := by intros; simp_all only [g,not_false_eq_true,dif_neg]
  have h : Tour (Valid (G.Orb i) q) G.R Step (g (K 0)) (g (K q)) := by
    apply (b G.pos G.odd).map g
    · intro x v j
      by_cases e : G.Orb i j
      · obtain ⟨l,rfl⟩ := pick j e
        rw [hit];exact ⟨(v _).1,fun _ => e⟩
      simp [miss _ _ e]
    · rintro x y _ _ ⟨a,e⟩
      refine ⟨a,fun j => ?_⟩
      have := e (f j)
      rw [hit,←mv,hit] at this
      exact this
    · have t : ∀ x y, Up x y → Up (g x) (g y) := by
        rintro x y ⟨l,v,h⟩
        refine ⟨f l,by rw [hit,hit,v],?_⟩
        intro j ne
        by_cases e : G.Orb i j
        · obtain ⟨k,rfl⟩ := pick j e
          rw [hit,hit,h k (fun t => ne (congrArg f t))]
        rw [miss _ _ e,miss _ _ e]
      exact fun x y _ _ e => e.1.imp (t x y) (t y x)
    intro w v
    refine ⟨fun j => w (f j),fun j => ⟨(v _).1,fun _ => trivial⟩,?_⟩
    rintro y _ ⟨a,e⟩
    refine ⟨a,?_⟩
    intro j
    by_cases r : G.Orb i j
    · obtain ⟨k,rfl⟩ := pick j r
      rw [←mv,hit];exact e k
    rw [miss _ _ (fun h => r ((G.stable i a j).mp h))]
    exact byContradiction (fun ne => r ((v _).2 ne))
  have k : g (K 0)=K 0 := by funext j; simp [g,K]
  have l : g (K q)=mark (G.Orb i) q := by funext j; simp [g,K,mark]
  rwa [k,l] at h

theorem Wheel.markCorner (G : Wheel n) (_a : G.Stable A) {B : Fin n → Prop}
    (u : ∀ i, B i → A i) (d : G.Stable B) (q) : G.Corner A q (mark B q) := by
  refine ⟨?_,?_,?_⟩
  · intro i; by_cases e : B i <;> simp [mark,e] <;> exact fun _ => u _ e
  · intro b i; simp [mark,d b i]
  intro i;by_cases e : B i <;> simp [mark,e]

theorem Wheel.par (G : Wheel n) (a : G.Stable A) (i) (ai : A i) (o : q%2=1) (p : Nat) :
    ∃ y, G.Corner A q y ∧ wt y%2=p%2 := by
  by_cases e : p%2=0
  · exact ⟨K 0,⟨fun _ => by simp [K],fun _ _ => rfl,fun _ => .inl rfl⟩,by simp [wtK,e]⟩
  have s := G.markCorner a (B:=G.Orb i) (by rintro j ⟨b,rfl⟩;exact (a b i).mpr ai) (G.stable i) q
  exact ⟨_,s,by rw [wtMark,G.sz,Nat.mul_mod,G.odd,o];omega⟩
end
end W1

import CornerTour
import Interface

/-! Corner paths when every position has its own even alphabet {0,...,Q i}.
Q i = 0 freezes a position. This extends `Wheel.corners` (one alphabet) and is
the local input of the threshold lift. -/
namespace W1
open Classical
noncomputable section
variable {n : Nat} {Q x y : W n}

/-- Paths between the extreme constants, with no condition at intermediate constants. -/
def Plain (q : Nat) := ∀ {m} (h : 0<m) (o : m%2=1),
    Tour (Valid (U m) q) (full h o).R Step (K 0) (K q)

variable {q : Nat} in
/-- `Wheel.block`, using only a plain path. -/
theorem Wheel.blockPlain (G : Wheel n) (i) (b : Plain q) :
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
      exact fun x y _ _ e => e.imp (t x y) (t y x)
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

def Under (Q x : W n) := ∀ i, x i≤Q i
/-- A word fixed by the action, with an extreme digit at every position. -/
def Wheel.Box (G : Wheel n) (Q x : W n) := Under Q x ∧ G.Static x ∧ ∀ i, x i=0 ∨ x i=Q i

theorem Wheel.stepBox (G : Wheel n) (i) (Qs : G.Static Q) (o : Q i%2=1)
    (p : Nat) : ∃ z, G.Box Q z ∧ wt z%2=p%2 := by
  by_cases e : p%2=0
  · exact ⟨K 0,⟨fun _ => Nat.zero_le _,fun _ _ => rfl,fun _ => .inl rfl⟩,by simp [wtK,e]⟩
  refine ⟨mark (G.Orb i) (Q i),⟨?_,?_,?_⟩,by rw [wtMark,G.sz,Nat.mul_mod,G.odd,o];omega⟩
  · intro j;by_cases h : G.Orb i j
    · rw [mark,if_pos h];obtain ⟨a,rfl⟩ := h;rw [Qs a i];exact Nat.le_refl _
    rw [mark,if_neg h];exact Nat.zero_le _
  · intro a j;simp [mark,G.stable i a j]
  intro j;by_cases h : G.Orb i j
  · rw [mark,if_pos h];obtain ⟨a,rfl⟩ := h;rw [Qs a i];exact .inr rfl
  exact .inl (by rw [mark,if_neg h])

/-- `Wheel.splitFib` with position-dependent bounds. -/
theorem Wheel.splitUnder (G : Wheel n) {L : Fin n → Prop} (l : G.Stable L)
    (s : Under (cut L Q) x) {z t} (H : Wheel n)
    (incl : ∀ a, ∃ b, G.Fix x b ∧ H.p a=G.p b)
    (surj : ∀ b, G.Fix x b → ∃ a, H.p a=G.p b)
    (tr : Tour (Under (cut (fun i => ¬L i) Q)) H.R Step z t) :
    Tour (fun w => Under Q w ∧ cut L w=x) G.R Step (plus x z) (plus x t) := by
  have val : ∀ r, Under (cut (fun i => ¬L i) Q) r → Under Q (plus x r) ∧ cut L (plus x r)=x := by
    intro r v
    have g : ∀ i, L i → r i=0 := fun i h => by have := v i;simp [cut,h] at this;exact this
    have f : ∀ i, ¬L i → x i=0 := fun i h => by have := s i;simp [cut,h] at this;exact this
    constructor
    · intro i
      by_cases e : L i
      · have := s i;simp only [cut,if_pos e] at this;simp only [plus,g _ e];omega
      have := v i;simp only [cut,if_pos e] at this;simp only [plus,f _ e];omega
    funext i; by_cases e : L i
    · simp [cut,e,plus,g i e]
    simp [cut,e,f i e]
  have rot : ∀ w b i, cut L (fun j => w (G.p b j)) i=cut L w (G.p b i) := by
    intro w b i; simp [cut,l b i]
  apply tr.map (plus x) val
  · rintro r w vr vw ⟨b,e⟩
    have fx : G.Fix x b := by
      intro i
      calc
        _ = cut L (plus x w) (G.p b i) := by rw [(val _ vw).2]
        _ = cut L (plus x r) i := by rw [←rot,←(funext e)]
        _ = x i := by rw [(val _ vr).2]
    obtain ⟨j,ej⟩ := surj b fx
    refine ⟨j,?_⟩
    intro i
    rw [ej]
    have t := e i
    simp only [plus,fx i] at t;omega
  · intro r w _ _ h
    rw [plusComm x r,plusComm x w]
    exact h.plusR _
  rintro w ⟨v,ex⟩
  refine ⟨cut (fun i => ¬L i) w,?_,?_⟩
  · intro i
    by_cases e : L i
    · simp [cut,e]
    simpa [cut,e] using v i
  rintro r _ ⟨a,h⟩
  obtain ⟨b,fb,eq⟩ := incl a
  refine ⟨b,?_⟩
  intro i
  have g := congrFun (splitPlus L w) i
  rw [ex] at g
  rw [←g,plus,plus,fb,h,eq]

theorem Wheel.alignUnder (G : Wheel n) (Qs : G.Static Q) {f : W n → W n}
    (eq : ∀ w b i, f (fun j => w (G.p b j)) i=f w (G.p b i))
    (w z) (v : Under Q w) (r : G.R (f w) z) :
    ∃ u, Under Q u ∧ f u=z ∧ ∀ y, G.R u y → G.R w y := by
  obtain ⟨b,d⟩ := G.sym r
  refine ⟨fun j => w (G.p b j),fun i => by rw [←Qs b i];exact v _,
    funext (fun i => (eq _ b i).trans (d i).symm),fun _ h => G.trans (G.sym ⟨b,fun _ => rfl⟩) h⟩

/-- **Mixed corner lemma.** Extreme invariant words of different parity are joined. -/
theorem Wheel.boxes (G : Wheel n) (Qs : G.Static Q)
    (base : ∀ i, Q i≠0 → Q i%2=1 ∧ Plain (Q i))
    (cx : G.Box Q x) (cy : G.Box Q y) (dif : wt x%2≠wt y%2) :
    Tour (Under Q) G.R Step x y := by
  induction bound : size (fun i => Q i≠0) using Nat.strongRecOn generalizing G Q x y with
  | ind d ih =>
    obtain ⟨i,e⟩ : ∃ i, x i≠y i := by
      apply byContradiction; intro h
      apply dif; rw [show x=y from funext (fun j => byContradiction (fun t => h ⟨j,t⟩))]
    have ai : Q i≠0 := by have := cx.1 i;have := cy.1 i;omega
    let q := Q i
    have o : q%2=1 := (base i ai).1
    let L := G.Orb i
    let B := cut (fun j => ¬L j) Q
    have li : L i := G.orb i
    have l : G.Stable L := G.stable i
    have Bs : G.Static B := fun b j => by simp [B,cut,l b j,Qs b j]
    have cap : cut L Q=mark L q := by
      funext j;by_cases t : L j
      · simp only [cut,mark,if_pos t];obtain ⟨b,rfl⟩ := t;exact Qs b i
      simp only [cut,mark,if_neg t]
    have k : ∀ r, G.Box Q r → cut L r=mark L (r i) := by
      intro r cr
      funext j
      by_cases t : L j
      · simp only [cut,mark,if_pos t]
        obtain ⟨b,rfl⟩ := t; exact cr.2.1 _ _
      simp only [cut,mark,if_neg t]
    have sl : ∀ r, G.Box Q r → G.Box B (cut (fun i => ¬L i) r) := by
      intro r c
      refine ⟨?_,fun b i => by simp [cut,l b i,c.2.1 b i],?_⟩
      · intro j;by_cases e : L j
        · simp [B,cut,e]
        simpa [B,cut,e] using c.1 j
      intro j;by_cases e : L j
      · simp [cut,e]
      simpa [B,cut,e] using c.2.2 j
    have same : Valid L q=Under (cut L Q) := by
      funext r;apply propext;rw [cap];constructor
      · intro v j;by_cases t : L j
        · rw [mark,if_pos t];exact (v j).1
        rw [mark,if_neg t];exact Nat.le_of_eq (byContradiction (fun ne => t ((v j).2 ne)))
      intro v j
      have := v j
      by_cases t : L j
      · rw [mark,if_pos t] at this;exact ⟨this,fun _ => t⟩
      rw [mark,if_neg t] at this;exact ⟨by omega,fun ne => absurd (Nat.le_zero.mp this) ne⟩
    have b0 : mark L 0=K 0 := by funext j; simp [mark,K]
    have route : Tour (Valid L q) G.R Step (cut L x) (cut L y) := by
      rw [k _ cx,k _ cy]
      have r := G.blockPlain i (base i ai).2
      rcases cx.2.2 i with h|h <;> rcases cy.2.2 i with g|g <;> try omega
      · rw [h,g,b0];exact r
      rw [h,g,b0];exact r.rev (fun _ _ => G.sym) (fun _ _ => Or.symm)
    by_cases empty : ∀ j, Q j≠0 → L j
    · have eq : cut L Q=Q := by
        funext j;by_cases g : L j
        · simp [cut,g]
        simp only [cut,if_neg g];exact Eq.symm (byContradiction (fun ne => g (empty j ne)))
      have t : ∀ r, Under Q r → cut L r=r := by
        intro r v;funext j
        by_cases g : L j
        · simp [cut,g]
        have := v j
        have z : Q j=0 := byContradiction (fun ne => g (empty j ne))
        simp only [cut,if_neg g];omega
      rw [t _ cx.1,t _ cy.1,same,eq] at route
      exact route
    obtain ⟨j,bj⟩ : ∃ j, Q j≠0 ∧ ¬L j := by
      apply byContradiction;intro z;apply empty
      exact fun j aj => byContradiction (fun h => z ⟨j,aj,h⟩)
    have Bj : B j=Q j := by simp only [B,cut,if_pos bj.2]
    rw [same] at route
    let port := fun (p : Nat) (r w : W n) => ∃ z, G.Box B z ∧ w=plus r z ∧ wt w%2=p%2
    apply route.expand (cut L) (port (wt x)) (port (wt y))
    · intro w v k
      by_cases h : L k
      · simpa [cut,h] using v k
      simp [cut,h]
    · rintro w z _ _ ⟨b,g⟩
      exact ⟨b,fun k => by simp [cut,l b k,g k]⟩
    · exact fun w z v _ => G.alignUnder Qs (f:=cut L) (fun _ b k => by simp [cut,l b k]) w z v
    · exact ⟨_,sl _ cx,(splitPlus L x).symm,rfl⟩
    · exact ⟨_,sl _ cy,(splitPlus L y).symm,rfl⟩
    · intro r w _ _ e
      obtain ⟨z,v,h⟩ := G.stepBox j Bs (by rw [Bj];exact (base j bj.1).1) (wt y+wt r)
      have := wtStep e
      exact ⟨_,_,⟨z,v,rfl,by rw [wPlus];omega⟩,⟨z,v,rfl,by rw [wPlus];omega⟩,e.plusR z⟩
    rintro r _ _ v ⟨z,cz,rfl,hz⟩ ⟨w,cw,rfl,hw⟩
    obtain ⟨H,inc,surj⟩ := G.sub r
    have sm : size (fun j => B j≠0)<d := by
      rw [←bound]
      refine sizeLt (fun j h => ?_) i (fun h => h (by simp [B,cut,li])) ai
      intro z;apply h;by_cases g : L j <;> simp [B,cut,g,z]
    have st : H.Static B := by
      intro b j; obtain ⟨t,_,f⟩ := inc b;rw [f];exact Bs t j
    have c : ∀ f, G.Box B f → H.Box B f := by
      intro f g
      refine ⟨g.1,?_,g.2.2⟩
      intro b j; obtain ⟨t,_,e⟩ := inc b;rw [e];exact g.2.1 _ _
    have bb : ∀ j, B j≠0 → B j%2=1 ∧ Plain (B j) := by
      intro j h
      by_cases g : L j
      · exact (h (by simp [B,cut,g])).elim
      have : B j=Q j := by simp only [B,cut,if_pos g]
      rw [this] at h ⊢;exact base j h
    rw [wPlus] at hz hw
    exact G.splitUnder l v H inc surj (ih _ sm H st bb (c _ cz) (c _ cw) (by omega) rfl)
end
end W1
#print axioms W1.Wheel.boxes

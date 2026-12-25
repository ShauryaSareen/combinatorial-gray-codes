import Mixed

/-! # The threshold lift
Split the digits 0,...,p+q+1 into a low part 0..p and a high part p+1..p+q+1 and read a
fine word as the binary word of its high positions. A Hamilton path or cycle of a family of
binary necklaces lifts to all fine necklaces over that family when both parts have even size,
or when the low part is {0}, the high part has even size, and no step deletes from a word
whose support is one orbit of its own stabilizer.
Cycles keep the closing rotation of the binary cycle. -/
namespace W1
open Classical
noncomputable section
variable {n p q : Nat} {x y z w : W n}

def Bin (x : W n) := ∀ i, x i≤1
def Cap (p q : Nat) (x : W n) : W n := fun i => if x i=0 then p else q
def fine (p : Nat) (x z : W n) : W n := fun i => z i+(if x i=0 then 0 else p+1)
def side (p : Nat) (w : W n) : W n := fun i => if w i≤p then 0 else 1

/-- Boundary word over x: extreme residual digits, constant along the stabilizer of x. -/
def Gate (G : Wheel n) (p q : Nat) (x z : W n) :=
  Under (Cap p q x) z ∧ (∀ a, G.Fix x a → G.Fix z a) ∧ ∀ i, z i=0 ∨ z i=Cap p q x i

theorem fineVal (v : Bin x) (r : Under (Cap p q x) z) :
    Under (K (p+q+1)) (fine p x z) ∧ side p (fine p x z)=x := by
  constructor
  · intro i;have := r i;unfold Cap at this;change z i+(if x i=0 then 0 else p+1)≤p+q+1
    by_cases h : x i=0
    · simp only [if_pos h] at this ⊢;omega
    simp only [if_neg h] at this ⊢;omega
  funext i;have a := r i;have b := v i;unfold Cap at a
  change (if z i+(if x i=0 then 0 else p+1)≤p then 0 else 1)=x i
  by_cases h : x i=0
  · simp only [if_pos h] at a ⊢;rw [if_pos (show z i+0≤p from a)];exact h.symm
  simp only [if_neg h] at a ⊢;rw [if_neg (show ¬z i+(p+1)≤p by omega)];omega

theorem fineWt (x z : W n) : wt (fine p x z)=wt z+size (fun i => x i≠0)*(p+1) := by
  rw [←wtMark,←wPlus];congr 1;funext i
  by_cases h : x i=0 <;> simp [fine,plus,mark,h]

theorem finePar (o : p%2=1) (x z : W n) : wt (fine p x z)%2=wt z%2 := by
  rw [fineWt,Nat.add_mod,Nat.mul_mod,show (p+1)%2=0 by omega];simp

theorem wtOdd (c : W n) (h : ∀ i, c i%2=1) : wt c%2=n%2 := by
  have e : c=fun i => ((c i/2)+(c i/2))+K (n:=n) 1 i := by funext i;have := h i;unfold K;omega
  rw [e,wtAdd,wtAdd,wtK];omega

theorem capFix {G : Wheel n} {a : Nat} (h : G.Fix x a) (i) : Cap p q x (G.p a i)=Cap p q x i := by
  unfold Cap;rw [h i]

/-! ### All words over one binary word -/
theorem fibre (G : Wheel n) (lo : p≠0 → p%2=1 ∧ Plain p) (hi : q%2=1 ∧ Plain q) (v : Bin x)
    (s : Gate G p q x z) (e : Gate G p q x w) (dif : wt z%2≠wt w%2) :
    Tour (fun u => Under (K (p+q+1)) u ∧ side p u=x) G.R Step (fine p x z) (fine p x w) := by
  obtain ⟨H,inc,sur⟩ := G.sub x
  have static : H.Static (Cap p q x) := by
    intro a i;obtain ⟨k,l,r⟩ := inc a;rw [r];exact capFix l i
  have box : ∀ r, Gate G p q x r → H.Box (Cap p q x) r := by
    intro r g
    refine ⟨g.1,?_,g.2.2⟩
    intro a i;obtain ⟨k,l,t⟩ := inc a;rw [t];exact g.2.1 k l i
  have base : ∀ i, Cap p q x i≠0 → Cap p q x i%2=1 ∧ Plain (Cap p q x i) := by
    intro i
    by_cases h : x i=0
    · have e : Cap p q x i=p := if_pos h
      rw [e];exact lo
    have e : Cap p q x i=q := if_neg h
    rw [e];exact fun _ => hi
  apply (H.boxes static base (box _ s) (box _ e) dif).map (fine p x) (fun _ => fineVal v)
  · rintro r u vr vu ⟨a,g⟩
    have fx : G.Fix x a := by
      intro i
      have t : side p (fine p x r) i=side p (fine p x u) (G.p a i) := by unfold side;rw [g i]
      rw [(fineVal v vr).2,(fineVal v vu).2] at t;exact t.symm
    obtain ⟨k,j⟩ := sur a fx
    refine ⟨k,?_⟩
    intro i
    have := g i
    unfold fine at this
    rw [j];rw [fx i] at this;omega
  · intro r u _ _ e
    exact e.plusR (fun i => if x i=0 then 0 else p+1)
  rintro u ⟨a,b⟩
  have key : ∀ i, u i=(u i-(if x i=0 then 0 else p+1))+(if x i=0 then 0 else p+1) ∧
      u i-(if x i=0 then 0 else p+1)≤Cap p q x i := by
    intro i
    have c := congrFun b i
    have d := a i
    unfold side at c;unfold K at d;unfold Cap
    by_cases h : u i≤p
    · rw [if_pos h] at c;simp [←c];omega
    rw [if_neg h] at c;simp [←c];omega
  refine ⟨fun i => u i-(if x i=0 then 0 else p+1),fun i => (key i).2,?_⟩
  rintro r _ ⟨k,g⟩
  obtain ⟨l,d,e⟩ := inc k
  refine ⟨l,?_⟩
  intro i
  have := g i
  have a := (key i).1
  rw [e] at this
  change u i=r (G.p l i)+(if x (G.p l i)=0 then 0 else p+1)
  rw [d i,←this];exact a

/-! ### Crossing a binary step -/
theorem spare (G : Wheel n) (po : p%2=1) (qo : q%2=1) (x : W n) (i) (e : Nat)
    (h : Flat x → e%2=0) : ∃ r, Gate G p q x r ∧ r i=0 ∧ wt r%2=e%2 := by
  by_cases g : e%2=0
  · exact ⟨K 0,⟨fun _ => Nat.zero_le _,fun _ _ _ => rfl,fun _ => .inl rfl⟩,rfl,by simp [wtK,g]⟩
  obtain ⟨j,ne⟩ : ∃ j, x j≠x i := by
    apply byContradiction;intro f;apply g;apply h
    have t : ∀ j, x j=x i := fun j => byContradiction (fun u => f ⟨j,u⟩)
    exact fun j k => (t j).trans (t k).symm
  obtain ⟨H,inc,sur⟩ := G.sub x
  have on : ∀ k, H.Orb j k → x k=x j := by
    rintro k ⟨a,rfl⟩;obtain ⟨b,f,r⟩ := inc a;rw [r];exact f j
  have cap : ∀ k, H.Orb j k → Cap p q x k=Cap p q x j := fun k t => by unfold Cap;rw [on k t]
  have odd : Cap p q x j%2=1 := by unfold Cap;split <;> assumption
  refine ⟨mark (H.Orb j) (Cap p q x j),⟨?_,?_,?_⟩,?_,?_⟩
  · intro k;by_cases t : H.Orb j k
    · rw [mark,if_pos t,cap k t];exact Nat.le_refl _
    rw [mark,if_neg t];exact Nat.zero_le _
  · intro a f k;obtain ⟨b,r⟩ := sur a f
    rw [←r];simp [mark,H.stable j b k]
  · intro k;by_cases t : H.Orb j k
    · exact .inr (by rw [mark,if_pos t,cap k t])
    exact .inl (by rw [mark,if_neg t])
  · exact if_neg (fun t => ne (on i t).symm)
  rw [wtMark,H.sz,Nat.mul_mod,H.odd,odd];omega

theorem Gate.invert {G : Wheel n} (no : n%2=1) (po : p%2=1) (qo : q%2=1) (r : Gate G p q x z) :
    Gate G p q x (fun i => Cap p q x i-z i) ∧ wt (fun i => Cap p q x i-z i)%2≠wt z%2 := by
  refine ⟨⟨fun i => Nat.sub_le _ _,fun a h i => ?_,fun i => ?_⟩,?_⟩
  · change Cap p q x (G.p a i)-z (G.p a i)=_;rw [capFix h,r.2.1 a h]
  · have := r.2.2 i;change _ - _ = 0 ∨ _ - _ = _;omega
  have e : (fun i => (Cap p q x i-z i)+z i)=Cap p q x := by
    funext i;have := r.1 i;omega
  have t := congrArg wt e
  have := wtOdd (Cap p q x) (fun i => by unfold Cap;split <;> assumption)
  rw [wtAdd] at t;omega

theorem freeGate {G : Wheel n} (f : G.FreeAt x) (v : ∀ i, z i=0 ∨ z i=Cap p q x i) :
    Gate G p q x z :=
  ⟨fun i => by have := v i;omega,fun a h i => by rw [f _ h i],v⟩

/-- Both parts even. Only constants restrict the parity. -/
theorem bridgeOdd (G : Wheel n) (no : n%2=1) (po : p%2=1) (qo : q%2=1) (vy : Bin y)
    (u : Up x y) (e : Nat) (g : Flat x ∨ Flat y → e%2=1) :
    ∃ z w, Gate G p q x z ∧ Gate G p q y w ∧ Up (fine p x z) (fine p y w) ∧
      wt (fine p x z)%2=e%2 := by
  obtain ⟨i,s,d⟩ := u
  have x0 : x i=0 := by have := vy i;omega
  have y1 : y i≠0 := by omega
  have cx : Cap p q x i=p := if_pos x0
  have same : ∀ j, j≠i → Cap p q x j=Cap p q y j := fun j h => by unfold Cap;rw [d j h]
  have step : ∀ z w : W n, z i=p → w i=0 → (∀ j, j≠i → z j=w j) →
      Up (fine p x z) (fine p y w) := by
    intro z w a b c
    refine ⟨i,by simp [fine,x0,y1,a,b],fun j h => by simp [fine,c j h,d j h]⟩
  rcases G.sep i (by omega : x i≠y i) d with f|f
  · obtain ⟨w,pw,wi,r⟩ := spare G po qo y i (e+1) (fun a => by have := g (.inr a);omega)
    let z : W n := fun j => if j=i then p else w j
    have a : z i=p := if_pos rfl
    have c : ∀ j, j≠i → z j=w j := fun j h => if_neg h
    have l := step z w a wi c
    refine ⟨z,w,freeGate f ?_,pw,l,?_⟩
    · intro j;by_cases h : j=i
      · rw [h,a,cx];exact .inr rfl
      rw [c j h,same j h];exact pw.2.2 j
    have t := wtUp l
    have := finePar po y w
    omega
  obtain ⟨r,pr,ri,t⟩ := spare G po qo x i (e+1) (fun a => by have := g (.inl a);omega)
  obtain ⟨pz,par⟩ := pr.invert no po qo
  let z : W n := fun j => Cap p q x j-r j
  let w : W n := fun j => if j=i then 0 else z j
  have a : z i=p := by simp only [z,ri,cx,Nat.sub_zero]
  have b : w i=0 := if_pos rfl
  have c : ∀ j, j≠i → z j=w j := fun j h => (if_neg h).symm
  refine ⟨z,w,pz,freeGate f ?_,step z w a b c,?_⟩
  · intro j;by_cases h : j=i
    · rw [h,b];exact .inl rfl
    rw [←c j h,←same j h];exact pz.2.2 j
  have := finePar po x z
  change wt z%2≠_ at par
  omega

/-- The two admissible splittings together. For p=0 this is `common`, the exact boundary
criterion of the alphabet theorem. -/
theorem bridge (G : Wheel n) (no : n%2=1) (po : p=0 ∨ p%2=1) (qo : q%2=1)
    (vx : Bin x) (vy : Bin y) (u : Up x y) (e : Nat)
    (flat : p≠0 → Flat x ∨ Flat y → e%2=1)
    (orient : p=0 → Flat x ∨ MonoSupport G y → e%2=0) :
    ∃ z w, Gate G p q x z ∧ Gate G p q y w ∧ Up (fine p x z) (fine p y w) ∧
      wt (fine p x z)%2=e%2 := by
  rcases po with rfl|po
  · obtain ⟨z,pz,pw,r⟩ := common (G:=G) (fun i => ⟨vx i,fun _ => trivial⟩)
      (fun i => ⟨vy i,fun _ => trivial⟩) u qo e (orient rfl)
    have eq : ∀ v : W n, Bin v → fine 0 v z=plus z v := by
      intro v b;funext i;have := b i
      by_cases h : v i=0
      · simp [fine,plus,h]
      simp only [fine,plus,if_neg h];omega
    have gate : ∀ v : W n, Port G (supp v) v z q → Gate G 0 q v z := by
      intro v g
      have key : ∀ i, z i=0 ∨ z i=Cap 0 q v i := by
        intro i;by_cases h : v i=0
        · exact .inl (byContradiction (fun ne => (g.1 i).2 ne h))
        rw [Cap,if_neg h];exact g.2.2 i
      exact ⟨fun i => by have := key i;omega,g.2.1,key⟩
    refine ⟨z,z,gate x pz,gate y pw,?_,by rw [eq x vx];exact r⟩
    rw [eq x vx,eq y vy,plusComm z x,plusComm z y];exact u.plusR z
  exact bridgeOdd G no po qo vy u e (flat (by omega))
end
end W1
#print axioms W1.fibre
#print axioms W1.bridge

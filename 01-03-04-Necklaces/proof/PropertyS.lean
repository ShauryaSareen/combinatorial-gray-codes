import FineRepair
/-! Property S for the repaired list of binary necklaces of odd length, as a statement about words. -/
namespace DD
variable {n : Nat} {hn : 0<n} {a b c : Word n} {l : List (Word n)}

/-- The ones of `a` form one orbit under the rotations that fix `a`. -/
def SupportOrbit (hn : 0<n) (a : Word n) : Prop :=
  ∀ i j : Fin n, a i=true → a j=true → ∃ s, rot hn a s=a ∧ (i.val+s)%n=j.val

/-- `b` is `a` with exactly one zero changed to a one. -/
def AddsOne (a b : Word n) : Prop :=
  ∃ i, a i=false ∧ b i=true ∧ ∀ j, j≠i → b j=a j

/-- **Property S.** The step leaving a word with nonempty proper one-orbit support adds a one. -/
def PropertyS (hn : 0<n) (l : List (Word n)) : Prop :=
  ∀ a b u v, l=u++a::b::v → (∃ i, a i=true) → (∃ i, a i=false) → SupportOrbit hn a → AddsOne a b

/-- Stronger, for at least two ones: both neighbours in the list have the extra one. -/
def BothAdd (hn : 0<n) (l : List (Word n)) : Prop :=
  ∀ a b u v, l=u++a::b::v →
    (SupportOrbit hn a → (∃ i j, i≠j ∧ a i=true ∧ a j=true) → (∃ i, a i=false) → AddsOne a b) ∧
    (SupportOrbit hn b → (∃ i j, i≠j ∧ b i=true ∧ b j=true) → (∃ i, b i=false) → AddsOne b a)

def FineStep (hn : 0<n) (a b : Word n) := Fine n (stream hn a) (stream hn b)

theorem streamAt (a : Word n) (i : Fin n) : stream hn a i.val=a i := by
  simp [stream,Nat.mod_eq_of_lt i.isLt]

theorem SupportOrbit.stream (h : SupportOrbit hn a) : OneOrbit (stream hn a) := by
  intro i j x y
  obtain ⟨s,f,e⟩ := h ⟨i%n,Nat.mod_lt _ hn⟩ ⟨j%n,Nat.mod_lt _ hn⟩ x y
  have p := periodic hn a
  have g : R (DD.stream hn a) s=DD.stream hn a := by rw [←stream_rot,f]
  change (i%n+s)%n=j%n at e
  rw [←p.red j,←e,p.red,Nat.add_comm,←rr,g,p.red]

theorem spacedOf (h : SupportOrbit hn a) (two : ∃ i j, i≠j ∧ a i=true ∧ a j=true)
    (z : ∃ i, a i=false) : Spaced n (stream hn a) := by
  obtain ⟨i,j,ne,x,y⟩ := two
  obtain ⟨k,w⟩ := z
  obtain ⟨s,f,e⟩ := h i j x y
  have p := periodic hn a
  have g : R (stream hn a) s=stream hn a := by rw [←stream_rot,f]
  refine ⟨h.stream,⟨i,by rwa [streamAt]⟩,⟨k,by rwa [streamAt]⟩,s%n,?_,Nat.mod_lt _ hn,(p.red s).trans g⟩
  apply Nat.pos_of_ne_zero;intro s0
  apply ne;apply Fin.ext
  have := Nat.mod_lt s hn
  rw [Nat.add_mod,s0,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt] at e
  exact e

theorem FineStep.adds (h : FineStep hn a b) (s : Spaced n (stream hn a)) : AddsOne a b := by
  obtain ⟨⟨i,l,ne,t⟩,u,_⟩ := h
  have u := u s i
  refine ⟨⟨i,l⟩,?_,?_,fun j w => ?_⟩
  · refine (streamAt (hn:=hn) a ⟨i,l⟩).symm.trans ?_
    change stream hn a i=false
    revert u ne;cases stream hn a i <;> cases stream hn b i <;> simp
  · refine (streamAt (hn:=hn) b ⟨i,l⟩).symm.trans ?_
    change stream hn b i=true
    revert u ne;cases stream hn a i <;> cases stream hn b i <;> simp
  have := t j.val j.isLt (fun e => w (Fin.ext e))
  rw [streamAt,streamAt] at this;exact this.symm

theorem alignFine (e : FineAdj hn a b) (k : Nat) :
    ∃ t, FineStep hn (rot hn a k) (rot hn b t) := by
  obtain ⟨i,j,f⟩ := e
  have h := f.rot (periodic hn _) (periodic hn _) (n-i%n+k)
  rw [←stream_rot,←stream_rot,rot_add,rot_add] at h
  have eq : rot hn a (i+(n-i%n+k)) = rot hn a k := by
    rw [←rot_red (i+_),←Nat.mod_add_mod]
    have := Nat.mod_lt i hn
    rw [show i%n+(n-i%n+k)=n+k by omega,Nat.add_mod_left,rot_red]
  rw [eq] at h
  exact ⟨_,h⟩

theorem liftFine (h : Walk (FineAdj hn) (a::l)) (k : Nat) :
    ∃ m, (rot hn a k :: m).map (rep hn) = (a::l).map (rep hn) ∧
      Walk (FineStep hn) (rot hn a k :: m) := by
  induction l generalizing a k with
  | nil =>
    refine ⟨[],by simp [rep_rot],?_⟩
    intro x y u v r
    have := congrArg List.length r;simp at this;omega
  | cons b l ih =>
    obtain ⟨j,g⟩ := alignFine (h a b [] l rfl) k
    obtain ⟨m,t,w⟩ := ih (a:=b) (fun x y u v z => h x y (a::u) v (by simp [z])) j
    refine ⟨rot hn b j :: m,?_,?_⟩
    · rw [List.map_cons,List.map_cons (a:=a),rep_rot,t]
    intro x y u v e
    cases u with
    | nil =>
      simp at e
      rw [←e.1,←e.2.1];exact g
    | cons d u => exact w x y u v (List.cons.inj e).2

theorem codeOf (nd : (l.map (rep hn)).Nodup) (cov : ∀ a, rep hn a ∈ l.map (rep hn))
    (w : Walk (FineStep hn) l) : Code hn l := by
  have aux : ∀ L : List (Word n), (L.map (rep hn)).Nodup →
      ∀ b, b ∈ L → ∀ c, c ∈ L → rep hn b=rep hn c → b=c := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons,List.nodup_cons]
      rintro ⟨f,d⟩ b u c v e
      rcases List.mem_cons.mp u with rfl|u1 <;> rcases List.mem_cons.mp v with rfl|v1
      · rfl
      · exact False.elim (f (List.mem_map.mpr ⟨_,v1,e.symm⟩))
      · exact False.elim (f (List.mem_map.mpr ⟨_,u1,e⟩))
      · exact ih d _ u1 _ v1 e
  refine ⟨nodup_map nd,?_,fun x y u v e => (w x y u v e).1.one⟩
  intro x
  obtain ⟨y,v,e⟩ := List.mem_map.mp (cov x)
  refine ⟨y,v,rep_rel e.symm,?_⟩
  rintro _ b j _ rfl
  exact aux _ nd _ b _ v ((rep_rot _).trans e.symm)

theorem reverseWalk {E : Word n → Word n → Prop} (s : ∀ a b, E a b → E b a) (w : Walk E l) :
    Walk E l.reverse := by
  intro x y u v g
  have e := congrArg List.reverse g
  exact s _ _ (w y x v.reverse u.reverse (by simpa using e))
theorem FineStep.swap (h : FineStep hn a b) : FineStep hn b a := Fine.swap h

/-- a neighbour of a constant word is a rotation of one fixed word -/
def dot (n : Nat) (b : Bool) : Word n := fun i => if i.val=0 then !b else b
theorem dotNeighbour {x : Word n} {b : Bool} (g : FineStep hn x (fun _ => b)) :
    rep hn x=rep hn (dot n b) := by
  obtain ⟨⟨i,u,f,h⟩,_⟩ := g
  have t : rot hn x i=dot n b := by
    funext k
    simp only [rot,dot]
    by_cases g : k.val=0
    · simp [g,Nat.mod_eq_of_lt u]
      simp only [stream,Nat.mod_eq_of_lt u] at f
      cases b <;> simp_all
    have ne : (i+k.val)%n≠i := by
      by_cases w : i+k.val<n
      · rw [Nat.mod_eq_of_lt w];omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    rw [if_neg g]
    have e := Nat.mod_lt (i+k.val) hn
    simpa [stream,Nat.mod_eq_of_lt e] using h _ e ne
  rw [←t,rep_rot]

theorem constEnd (nd : (l.map (rep hn)).Nodup) (h : Code hn l) (w : Walk (FineStep hn) l) (b : Bool) :
    (∃ u, l=(fun _ => b)::u) ∨ (∃ u, l=u++[(fun _ => b)]) := by
  obtain ⟨x,m,⟨i,_,rfl⟩,_⟩ := h.2.1 (fun _ => b)
  change (fun _ => b) ∈ l at m
  obtain ⟨a,d,e⟩ := List.append_of_mem m
  cases d with
  | nil => exact .inr ⟨a,e⟩
  | cons y d =>
    rcases List.eq_nil_or_concat a with rfl|⟨t,z,rfl⟩
    · exact .inl ⟨_,by simpa using e⟩
    exfalso
    have p := dotNeighbour (w z (fun _ => b) t (y::d) (by simpa using e))
    have q := dotNeighbour (w (fun _ => b) y (t++[z]) d (by simpa using e)).swap
    rw [e,List.concat_eq_append,List.append_assoc,List.map_append] at nd
    have := (List.nodup_append.mp nd).2.1
    simp [p,q] at this

/-- `l` realizes the constructed quotient path: its classes in order are those of a rearrangement `P` of the
canonical list `Q` in which every step is an uncut step of `Q` or one of the inserted repair links. -/
def Constructed (hn : 0<n) (l : List (Word n)) : Prop :=
  ∃ Q P, Ordered hn Q ∧ P.Perm Q ∧ Walk (Steps.RepairEdge hn) P ∧ l.map (rep hn)=P.map (rep hn)

/-- The construction gives a listing from the zero word to the one word with Property S, and both
neighbours of every one-orbit word with at least two ones and a zero have one more one. -/
theorem propertyS (hn : 0<n) (odd : n%2=1) :
    ∃ w, Code hn ((fun _ => false)::w++[(fun _ => true)]) ∧
      Constructed hn ((fun _ => false)::w++[(fun _ => true)]) ∧
      PropertyS hn ((fun _ => false)::w++[(fun _ => true)]) ∧
      BothAdd hn ((fun _ => false)::w++[(fun _ => true)]) := by
  obtain ⟨Q,r,s,t,OQ,S,p,Z⟩ := Steps.repaired hn odd
  have fw : Walk (FineAdj hn) r := fun x y u v e => (Z.walk x y u v e).fine odd
  obtain ⟨r',rfl⟩ := Z.cons
  obtain ⟨m,M,W⟩ := liftFine fw 0
  generalize rot hn s 0::m=l at M W
  have pm := p.map (rep hn)
  have nd : (l.map (rep hn)).Nodup := by rw [M];exact pm.nodup_iff.mpr S.1
  have cov : ∀ a, rep hn a ∈ l.map (rep hn) := by
    intro a;rw [M];apply pm.mem_iff.mpr;apply S.2.2
    exact ⟨Nat.zero_le _,by simpa using (List.length_filter_le a (List.finRange n))⟩
  have K : Constructed hn l := ⟨Q,_,OQ,p,Z.walk,M⟩
  clear M pm p Z fw S
  have aux : ∃ w, (((fun _ => false)::w).map (rep hn)).Nodup ∧
      (∀ a, rep hn a ∈ ((fun _ => false)::w).map (rep hn)) ∧ Walk (FineStep hn) ((fun _ => false)::w) ∧
      Constructed hn ((fun _ => false)::w) := by
    rcases constEnd nd (codeOf nd cov W) W false with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact ⟨w,nd,cov,W,K⟩
    have g := reverseWalk (fun _ _ => FineStep.swap) W
    have P := (List.reverse_perm (w++[(fun _ => false)])).map (rep hn)
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at g P
    refine ⟨w.reverse,P.nodup_iff.mpr nd,fun a => P.mem_iff.mpr (cov a),g,?_⟩
    obtain ⟨Q,p,o,pq,wp,e⟩ := K
    refine ⟨Q,p.reverse,o,(List.reverse_perm p).trans pq,reverseWalk (fun _ _ => Steps.RepairEdge.swap) wp,?_⟩
    have := congrArg List.reverse e
    simpa using this
  clear nd cov W K
  obtain ⟨w,nd,cov,W,K⟩ := aux
  have ne : (fun _ : Fin n => false) ≠ (fun _ => true) := by
    intro e;have := congrFun e ⟨0,hn⟩;contradiction
  have last : ∃ q, (fun _ => false)::w=(fun _ => false)::q++[(fun _ => true)] := by
    rcases constEnd nd (codeOf nd cov W) W true with ⟨q,m⟩|⟨q,m⟩
    · exact (ne (List.cons.inj m).1).elim
    cases q with
    | nil => exact (ne (List.cons.inj m).1).elim
    | cons a q =>
      obtain ⟨rfl,_⟩ := List.cons.inj m
      exact ⟨q,m⟩
  obtain ⟨q,e⟩ := last
  rw [e] at nd cov W K
  have C := codeOf nd cov W
  have two : BothAdd hn ((fun _ => false)::q++[(fun _ => true)]) := fun a b u v g =>
    ⟨fun s t z => (W a b u v g).adds (spacedOf s t z),
      fun s t z => (W a b u v g).swap.adds (spacedOf s t z)⟩
  refine ⟨q,C,K,?_,two⟩
  intro a b u v g on off O
  by_cases t : ∃ i j, i≠j ∧ a i=true ∧ a j=true
  · exact (two a b u v g).1 O t off
  -- a singleton: the only smaller word is zero, which has already been used
  obtain ⟨i,ai⟩ := on
  have single : ∀ j, j≠i → a j=false := fun j jn => Bool.eq_false_iff.mpr (fun aj => t ⟨j,i,jn,aj,ai⟩)
  obtain ⟨⟨k,l,kn,f⟩,_⟩ := W a b u v g
  have f' : ∀ j : Fin n, j≠⟨k,l⟩ → b j=a j := by
    intro j w
    have := f j.val j.isLt (fun e => w (Fin.ext e))
    rw [streamAt,streamAt] at this;exact this.symm
  have kn : a ⟨k,l⟩≠b ⟨k,l⟩ := by
    have x := streamAt (hn:=hn) a ⟨k,l⟩
    have y := streamAt (hn:=hn) b ⟨k,l⟩
    rw [←x,←y];exact kn
  by_cases ki : (⟨k,l⟩ : Fin n)=i
  · exfalso
    have b0 : b=(fun _ => false) := by
      funext j
      by_cases w : j=⟨k,l⟩
      · rw [w];rw [ki,ai] at kn;rw [ki];cases h : b i <;> simp_all
      rw [f' j w];exact single j (by rwa [←ki])
    have D := C.1
    rw [g,b0] at D
    cases u with
    | nil =>
      have := (List.cons.inj g).1
      rw [←this] at ai;contradiction
    | cons c u =>
      have := (List.cons.inj g).1
      rw [←this] at D
      simp at D
  have ak := single _ ki
  refine ⟨⟨k,l⟩,ak,?_,f'⟩
  rw [ak] at kn;cases h : b ⟨k,l⟩ <;> simp_all
end DD

import Threshold
import Totals

/-! # One lift, for paths and for cycles -/
namespace W1
open Classical
noncomputable section
variable {n p q : Nat} {x y z w s t : W n}

/-- Permitted binary steps. With both parts even the only demand is Paper 03's condition at
constants. With low part {0} no step may delete from a word whose support is one orbit of its
own stabilizer (Property S). -/
def Tame (G : Wheel n) (p : Nat) (x y : W n) := Rise x y ∧ (p=0 → MonoSupport G x → Up x y)

/-- A cyclic list of actual words, one per class of V, whose last word steps to the first word
moved by the shift a. -/
def Ring (V : W n → Prop) (G : Wheel n) (E : W n → W n → Prop) (a : Nat) :=
  ∃ s t l z, Road E s t l ∧ 3≤l.length ∧ (∀ x∈l, V x) ∧ l.Pairwise (fun x y => ¬G.R x y) ∧
    (∀ w, V w → ∃ y∈l, G.R w y) ∧ E t z ∧ ∀ i, z i=s (G.p a i)

/-- Fine words whose high positions form a binary word of V. -/
def Over (p q : Nat) (V : W n → Prop) (w : W n) := Under (K (p+q+1)) w ∧ V (side p w)

theorem Wheel.sameWt (G : Wheel n) (r : G.R x y) : wt x=wt y := by
  obtain ⟨b,e⟩ := r
  let L := List.finRange n
  have d : (L.map (G.p b)).Nodup := List.pairwise_map.mpr ((nd n).imp (fun e g => e (G.inj b g)))
  have perm : (L.map (G.p b)).Perm L := by
    refine permND d (nd n) ?_
    intro j
    exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr
      ⟨G.p (G.h-b%G.h) j,List.mem_finRange _,by rw [←G.add,Nat.add_comm,G.add,G.cancel]⟩⟩
  have s : ∀ u v : List (Fin n), u.Perm v → (u.map y).sum=(v.map y).sum := by
    intro u v t
    induction t with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ i j => exact i.trans j
  rw [funext e]
  simpa [L,wt,Function.comp_def] using s _ _ perm

theorem lenBound {V : Type} {l S : List V} (nd : l.Nodup) (m : l ⊆ S) : l.length ≤ S.length := by
  classical
  induction l generalizing S with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have j := m List.mem_cons_self
    have s : l ⊆ S.erase x := by
      intro v hv
      have ne : v≠x := by intro e;subst v; exact a hv
      exact (List.mem_erase_of_ne ne).mpr (m (List.mem_cons_of_mem _ hv))
    have q := ih b s
    have w := (List.perm_cons_erase j).length_eq
    simp only [List.length_cons] at w ⊢
    omega

theorem countOf {I : Type} {l m : List I} {R : I → I → Prop} (sy : ∀ x y, R x y → R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (d : l.Pairwise (fun x y => ¬R x y)) (c : ∀ x∈l, ∃ y∈m, R x y) : l.length≤m.length := by
  let f := fun x => if h : ∃ y∈m, R x y then choose h else x
  have g : ∀ x∈l, f x∈m ∧ R x (f x) := by
    intro x h;simp only [f,dif_pos (c x h)];exact choose_spec (c x h)
  have nd : (l.map f).Nodup := List.pairwise_map.mpr (d.imp_of_mem (fun {a b} ma mb ne e =>
    ne (tr _ _ _ (g a ma).2 (sy _ _ (e ▸ (g b mb).2)))))
  have sub : l.map f ⊆ m := by
    intro y h;obtain ⟨x,mx,rfl⟩ := List.mem_map.mp h;exact (g x mx).1
  simpa using lenBound nd sub

theorem sideMap (G : Wheel n) {w z : W n} (e : G.R w z) : G.R (side p w) (side p z) := by
  obtain ⟨a,g⟩ := e;exact ⟨a,fun i => by unfold side;rw [g i]⟩

theorem alignOver (G : Wheel n) (V : W n → Prop) (w i) (v : Over p q V w) (vi : V i)
    (r : G.R (side p w) i) :
    ∃ z, Over p q V z ∧ side p z=i ∧ ∀ y, G.R z y → G.R w y := by
  obtain ⟨u,a,b,c⟩ := G.alignUnder (Q:=K (p+q+1)) (fun _ _ => rfl) (f:=side p) (fun _ _ _ => rfl)
    w i v.1 r
  exact ⟨u,⟨a,b ▸ vi⟩,b,c⟩

theorem fibreOver (G : Wheel n) {V : W n → Prop} (lo : p≠0 → p%2=1 ∧ Plain p)
    (hi : q%2=1 ∧ Plain q) (v : Bin x) (vx : V x) (a : Gate G p q x z) (b : Gate G p q x w)
    (dif : wt (fine p x z)%2≠wt (fine p x w)%2) :
    Tour (fun u => Over p q V u ∧ side p u=x) G.R Step (fine p x z) (fine p x w) := by
  have e : (fun u => Over p q V u ∧ side p u=x)=(fun u => Under (K (p+q+1)) u ∧ side p u=x) := by
    funext u;apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ vx⟩,h.2⟩⟩
  rw [e]
  refine fibre G lo hi v a b ?_
  rw [fineWt,fineWt] at dif;omega

/-- **Common theorem, paths.** -/
theorem liftPath (h : 0<n) (o : n%2=1) (lo : p=0 ∨ p%2=1 ∧ Plain p) (hi : q%2=1 ∧ Plain q)
    (base : Tour Bin (full h o).R (Tame (full h o) p) (K 0) (K 1)) :
    Tour (Valid (U n) (p+q+1)) (full h o).R Step (K 0) (K (p+q+1)) := by
  let G := full h o
  have po : p=0 ∨ p%2=1 := lo.imp_right And.left
  have lo' : p≠0 → p%2=1 ∧ Plain p := fun ne => lo.resolve_left ne
  -- entry parity 1 for the split {0}|rest, 0 for two even parts
  obtain ⟨e,e2,ep,en⟩ : ∃ e, e<2 ∧ (p=0 → e=1) ∧ (p≠0 → e=0) := by
    by_cases c : p=0
    · exact ⟨1,by omega,fun _ => rfl,fun h => (h c).elim⟩
    exact ⟨0,by omega,fun h => (c h).elim,fun _ => rfl⟩
  let gate := fun (k : Nat) (x u : W n) => ∃ z, Gate G p q x z ∧ wt u%2=k ∧ u=fine p x z
  let entry := fun x u => (p=0 ∧ x=K 0 ∧ u=K 0) ∨ gate e x u
  have all : Valid (U n) (p+q+1)=Over p q (Bin (n:=n)) := by
    funext w;apply propext;constructor
    · exact fun v => ⟨fun i => (v i).1,fun i => by unfold side;split <;> omega⟩
    exact fun v i => ⟨v.1 i,fun _ => trivial⟩
  have zeroGate : ∀ x : W n, Gate G p q x (K 0) :=
    fun _ => ⟨fun _ => Nat.zero_le _,fun _ _ _ => rfl,fun _ => .inl rfl⟩
  have f0 : fine p (K (n:=n) 0) (K 0)=K 0 := by funext i;simp [fine,K]
  rw [all]
  apply base.expand (side p) entry (gate (1-e))
  · exact fun w v => v.2
  · exact fun w z _ _ r => sideMap G r
  · exact fun w i v vi r => alignOver G Bin w i v vi r
  · by_cases c : p=0
    · exact .inl ⟨c,rfl,rfl⟩
    exact .inr ⟨K 0,zeroGate _,by rw [wtK,en c];simp,f0.symm⟩
  · have fq : fine p (K (n:=n) 1) (K q)=K (p+q+1) := by funext i;simp [fine,K];omega
    refine ⟨K q,⟨fun i => by simp [Cap,K],fun _ _ _ => rfl,fun i => .inr (by simp [Cap,K])⟩,?_,fq.symm⟩
    rw [wtK,Nat.mul_mod,o]
    have := hi.1
    by_cases c : p=0
    · rw [ep c];omega
    rw [en c];have := (lo' c).1;omega
  · rintro x y vx vy ⟨⟨st,co⟩,pr⟩
    rcases st with u|u
    · obtain ⟨z,w,a,b,c,d⟩ := bridge (p:=p) (q:=q) G o po hi.1 vx vy u (1-e)
        (fun ne _ => by rw [en ne]) (fun z _ => by rw [ep z])
      have := wtUp c
      exact ⟨_,_,⟨z,a,by omega,rfl⟩,.inr ⟨w,b,by omega,rfl⟩,.inl c⟩
    have no : ¬Up x y := fun t => by have := wtUp t;have := wtUp u;omega
    have nf : ¬(Flat y ∨ Flat x) := fun g => no (co g.symm)
    obtain ⟨z,w,a,b,c,d⟩ := bridge (p:=p) (q:=q) G o po hi.1 vy vx u e
      (fun _ g => (nf g).elim)
      (fun pz g => (g.elim (fun g => nf (.inl g)) (fun g => no (pr pz g))).elim)
    have := wtUp c
    exact ⟨_,_,⟨w,b,by omega,rfl⟩,.inr ⟨z,a,by omega,rfl⟩,.inr c⟩
  rintro x u v vx (⟨pz,rfl,rfl⟩|⟨z,gz,ez,rfl⟩) ⟨w,gw,ew,rfl⟩
  · have w0 : w=K 0 := by
      funext i;have := gw.1 i;simp [Cap,K,pz] at this;exact this
    rw [w0,f0]
    refine ⟨[K 0],.one _,?_,by simp,?_⟩
    · intro w m
      rw [List.mem_singleton.mp m]
      exact ⟨⟨fun _ => Nat.zero_le _,fun i => by simp [side,K]⟩,by funext i;simp [side,K]⟩
    rintro w ⟨_,g⟩
    have we : w=K 0 := by
      funext i;have t := congrFun g i;unfold side at t
      by_cases c : w i≤p
      · change _=0;omega
      rw [if_neg c] at t;contradiction
    rw [we];exact ⟨_,by simp,G.rflR _⟩
  exact fibreOver G lo' hi vx vx gz gw (by omega)

/-- **Common theorem, cycles.** V is any family of nonconstant binary words. The closing shift a
of the binary cycle is kept. -/
theorem liftRing (h : 0<n) (o : n%2=1) (lo : p=0 ∨ p%2=1 ∧ Plain p) (hi : q%2=1 ∧ Plain q)
    {V : W n → Prop} (bin : ∀ x, V x → Bin x ∧ ¬Flat x) {a : Nat}
    (base : Ring V (full h o) (fun x y => Step x y ∧ (p=0 → MonoSupport (full h o) x → Up x y)) a) :
    Ring (Over p q V) (full h o) Step a := by
  let G := full h o
  have po : p=0 ∨ p%2=1 := lo.imp_right And.left
  have lo' : p≠0 → p%2=1 ∧ Plain p := fun ne => lo.resolve_left ne
  obtain ⟨s,t,l,c,r,len,v,d,cov,last,shift⟩ := base
  let gate := fun (k : Nat) (x u : W n) => ∃ z, Gate G p q x z ∧ wt u%2=k ∧ u=fine p x z
  have mid : ∀ x y, Bin x ∧ ¬Flat x → Bin y ∧ ¬Flat y →
      Step x y ∧ (p=0 → MonoSupport G x → Up x y) → ∃ u w, gate 0 x u ∧ gate 1 y w ∧ Step u w := by
    rintro x y vx vy ⟨st,pr⟩
    rcases st with u|u
    · obtain ⟨z,w,a,b,c,d⟩ := bridge (p:=p) (q:=q) G o po hi.1 vx.1 vy.1 u 0
        (fun _ g => (g.elim vx.2 vy.2).elim) (fun _ _ => rfl)
      have := wtUp c
      exact ⟨_,_,⟨z,a,by omega,rfl⟩,⟨w,b,by omega,rfl⟩,.inl c⟩
    have no : ¬Up x y := fun t => by have := wtUp t;have := wtUp u;omega
    obtain ⟨z,w,a,b,c,d⟩ := bridge (p:=p) (q:=q) G o po hi.1 vy.1 vx.1 u 1
      (fun _ g => (g.elim vy.2 vx.2).elim)
      (fun pz g => (g.elim vy.2 (fun g => no (pr pz g))).elim)
    have := wtUp c
    exact ⟨_,_,⟨w,b,by omega,rfl⟩,⟨z,a,by omega,rfl⟩,.inr c⟩
  have ends : t∈l := by
    clear len v d cov last mid shift
    induction r with
    | one => simp
    | cons _ _ ih => exact List.mem_cons_of_mem _ ih
  have cv : Bin c ∧ ¬Flat c := by
    have b := bin s (v s r.starts)
    refine ⟨fun i => by rw [shift];exact b.1 _,fun f => b.2 ?_⟩
    intro i j
    have back : ∀ k, G.p a (G.p (G.h-a%G.h) k)=k := fun k => by
      rw [←G.add,Nat.add_comm,G.add,G.cancel]
    have := f (G.p (G.h-a%G.h) i) (G.p (G.h-a%G.h) j)
    rwa [shift,shift,back,back] at this
  obtain ⟨u,w,gu,⟨z,gz,ez,rfl⟩,uw⟩ := mid t c (bin t (v t ends)) cv last
  -- pull the entry over the moved first word back to the first word itself
  let b := G.h-a%G.h
  have back : ∀ k, G.p a (G.p b k)=k := fun k => by rw [←G.add,Nat.add_comm,G.add,G.cancel]
  have sc : ∀ i, s i=c (G.p b i) := fun i => by rw [shift,back]
  let z' : W n := fun i => z (G.p b i)
  have comm : ∀ i j k, G.p i (G.p j k)=G.p j (G.p i k) := fun i j k => by
    rw [←G.add,Nat.add_comm,G.add]
  have gz' : Gate G p q s z' := by
    refine ⟨fun i => ?_,fun k f i => ?_,fun i => ?_⟩
    · have := gz.1 (G.p b i);unfold Cap at *;rwa [sc]
    · change z (G.p b (G.p k i))=z (G.p b i)
      rw [comm b k]
      refine gz.2.1 k (fun j => ?_) _
      have := f (G.p a j)
      rwa [sc,sc,comm b k,G.cancel] at this
    have := gz.2.2 (G.p b i);unfold Cap at *;rwa [sc]
  have rot : ∀ i, fine p s z' i=fine p c z (G.p b i) := fun i => by unfold fine;rw [sc]
  have wrot : wt (fine p s z')%2=1 := by
    rw [G.sameWt (x:=fine p s z') (y:=fine p c z) ⟨b,rot⟩];exact ez
  have tour : Tour (Over p q V) G.R Step (fine p s z') u := by
    have base : Tour V G.R (fun x y => Step x y ∧ (p=0 → MonoSupport G x → Up x y)) s t :=
      ⟨l,r,v,d,cov⟩
    apply base.expand (side p) (gate 1) (gate 0)
    · exact fun w v => v.2
    · exact fun w z _ _ r => sideMap G r
    · exact fun w i v vi r => alignOver G V w i v vi r
    · exact ⟨z',gz',wrot,rfl⟩
    · exact gu
    · exact fun x y vx vy e => mid x y (bin x vx) (bin y vy) e
    rintro x _ _ vx ⟨z,gz,ez,rfl⟩ ⟨w,gw,ew,rfl⟩
    exact fibreOver G lo' hi (bin x vx).1 vx gz gw (by omega)
  obtain ⟨m,r',v',d',cov'⟩ := tour
  refine ⟨fine p s z',u,m,fine p c z,r',?_,v',d',cov',uw,fun i => ?_⟩
  · refine Nat.le_trans len ?_
    rw [←List.length_map (f:=side p) (as:=m)]
    refine countOf (R:=G.R) (fun _ _ => G.sym) (fun _ _ _ => G.trans) d ?_
    intro x mx
    have g := fineVal (p:=p) (q:=q) (bin x (v x mx)).1 (z:=K 0) (fun _ => Nat.zero_le _)
    obtain ⟨y,my,e⟩ := cov' (fine p x (K 0)) ⟨g.1,g.2.symm ▸ v x mx⟩
    have := sideMap (p:=p) G e
    rw [g.2] at this
    exact ⟨_,List.mem_map.mpr ⟨y,my,rfl⟩,this⟩
  rw [rot,G.cancel]
end
end W1
#print axioms W1.liftPath
#print axioms W1.liftRing

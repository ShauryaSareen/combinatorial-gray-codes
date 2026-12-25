import Projection

/-! Pair consecutive digits. On a descending step a spare orbit is needed. The
orientation at coarse constants supplies exactly the exceptional constraint. -/
namespace W1
open Classical
variable {n c : Nat} {x y : W n}

def pairs (c : Nat) : Frame c 1 (2*c+1) where
  line k := 2*k
  read k := k/2
  on _ := True
  project := by intros;omega
  enc := by intros;omega
  dec := by intros;exact ⟨by omega,fun _ => trivial,by omega⟩

theorem Port.spare (G : Wheel n) (x : W n) (i : Fin n) (p : Nat) (h : Flat x → p%2=1) :
    ∃ r, Port G (U n) x r 1 ∧ r i=0 ∧ (wt r+p)%2=1 := by
  by_cases g : p%2=1
  · exact ⟨_,Port.zero G _ _ _,rfl,by simp [wtK,g]⟩
  obtain ⟨j,e⟩ : ∃ j, x j≠x i := by
    apply byContradiction
    intro f; apply g; apply h
    have t : ∀ j, x j=x i := fun j => byContradiction (fun u => f ⟨j,u⟩)
    exact fun j k => (t j).trans (t k).symm
  let A := fun j => x j≠x i
  obtain ⟨z,r,u⟩ := Port.pick (G:=G) (A:=A) (x:=x) (q:=1)
    (fun b d k => by simp [A,d k]) j e rfl 1
  exact ⟨z,⟨fun k => ⟨(r.1 k).1,fun _ => trivial⟩,r.2⟩,
    byContradiction (fun w => (r.1 i).2 w rfl),by omega⟩

theorem Port.invert {G : Wheel n} (o : n%2=1) (r : Port G (U n) x y 1) :
    Port G (U n) x (fun i => 1-y i) 1 ∧ wt (fun i => 1-y i)%2≠wt y%2 := by
  refine ⟨⟨fun _ => ⟨by dsimp;omega,fun _ => trivial⟩,fun a h i => by dsimp;rw [r.2.1 a h],fun i => by dsimp;omega⟩,?_⟩
  have e : (fun i => (1-y i)+y i)=K 1 := by funext i;have := (r.1 i).1;unfold K;omega
  have := congrArg wt e
  rw [wtK,wtAdd] at this;omega

theorem freePort {G : Wheel n} (f : G.FreeAt x) (v : ∀ i, y i≤1) :
    Port G (U n) x y 1 :=
  ⟨fun i => ⟨v i, fun _ => trivial⟩,fun a h i => by rw [f _ h i],fun i => by have := v i;omega⟩

theorem pairPort {h : 0<n} {o : n%2=1} (p : Nat)
    (u : Up x y) (g : Flat x ∨ Flat y → p%2=1) :
    ∃ z t, Port (full h o) (U n) x z 1 ∧ Port (full h o) (U n) y t 1 ∧
      wt z%2=p%2 ∧ wt t%2≠p%2 ∧ Up ((pairs c).make x z) ((pairs c).make y t) := by
  obtain ⟨i,e,d⟩ := u
  let G := full h o
  have step : ∀ z t, z i=1 → t i=0 → (∀ j, j≠i → z j=t j) →
      Up ((pairs c).make x z) ((pairs c).make y t) := by
    intro z t zi ti same
    exact ⟨i,by simp [pairs,Frame.make,plus,e,zi,ti];omega,fun j r => by simp [Frame.make,plus,same _ r,d _ r]⟩
  rcases G.sep i (by omega : x i≠y i) d with f|f
  · obtain ⟨t,pt,ti,r⟩ := Port.spare G y i p (fun a => g (.inr a))
    let z := fun j => if j=i then 1 else t j
    have a : z i=1 := by simp [z]
    have s : ∀ j, j≠i → z j=t j := fun j k => if_neg k
    have l : Up t z := ⟨i,by omega,fun j k => (s _ k).symm⟩
    have := wtUp l
    exact ⟨z,t,freePort f (fun j => by unfold z;split;omega;exact (pt.1 j).1),pt,
      by omega,by omega,step z t a ti s⟩
  obtain ⟨w,pw,wi,r⟩ := Port.spare G x i p (fun a => g (.inl a))
  obtain ⟨pz,par⟩ := Port.invert o pw
  let z := fun j => 1-w j
  let t := fun j => if j=i then 0 else z j
  have a : z i=1 := by simp [z,wi]
  have b : t i=0 := by simp [t]
  have s : ∀ j, j≠i → z j=t j := fun j k => (if_neg k).symm
  have l : Up t z := ⟨i,by omega,fun j k => (s _ k).symm⟩
  have := wtUp l
  change wt z%2≠wt w%2 at par
  exact ⟨z,t,pz,freePort f (fun j => by unfold t;split;omega;exact (pz.1 j).1),by omega,by omega,step z t a b s⟩

theorem pairLift (b : OddPath c) : OddPath (2*c+1) := by
  intro n h o
  let G := full h o
  let F := pairs c
  let port := fun p x w => ∃ z, Port G (U n) x z 1 ∧ wt z%2=p ∧ w=F.make x z
  apply F.lift h o (b h o) (port 0) (port 1)
  · exact ⟨_,Port.zero G _ _ _,by simp [wtK],rfl⟩
  · exact ⟨_,Port.top G _ _,oddK o rfl,by funext i;simp [F,pairs,K,Frame.make,plus,Nat.add_comm]⟩
  · intro x y vx vy r
    rcases r.1 with a|a
    · obtain ⟨z,t,pz,pt,ez,et,u⟩ := pairPort (c:=c) (h:=h) (o:=o) 1 a (fun _ => rfl)
      exact ⟨_,_,⟨z,pz,ez,rfl⟩,⟨t,pt,by omega,rfl⟩,⟨.inl u,fun _ => u⟩⟩
    have notflat : ¬(Flat x ∨ Flat y) := fun e => by
      have := wtUp (r.2 e);have := wtUp a;omega
    obtain ⟨t,z,pt,pz,et,ez,u⟩ := pairPort (c:=c) (h:=h) (o:=o) 0 a (fun e => (notflat e.symm).elim)
    exact ⟨_,_,⟨z,pz,by omega,rfl⟩,⟨t,pt,et,rfl⟩,
      ⟨.inr u,fun e => (notflat (e.imp (F.force vx pz.1) (F.force vy pt.1))).elim⟩⟩
  rintro x _ _ v ⟨z,pz,ez,rfl⟩ ⟨t,pt,et,rfl⟩
  apply F.fib h o v binaryBase rfl pz pt (by omega)
  intro f
  refine ⟨?_,?_,fun _ => trivial⟩
  · rcases pz.extreme f with e|e
    · exact e
    rw [e,oddK o rfl] at ez;contradiction
  rcases pt.extreme f with e|e
  · simp [e,wtK] at et
  exact e
end W1

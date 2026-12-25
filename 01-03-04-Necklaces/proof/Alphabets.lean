import EvenAlphabet

/-! For odd alphabet size, separate zero and group all positive letters.
In common, a single active orbit on the larger side forces an increasing step.
The final induction parameter q is the largest digit, so the alphabet size is q+1. -/
namespace W1
open Classical
variable {n q : Nat} {x y : W n}

def positive (q : Nat) : Frame 1 q (q+1) where
  line k := k
  read k := if k=0 then 0 else 1
  on k := k≠0
  project := by intros;split <;> omega
  enc := by intros;split <;> omega
  dec := by intros;split <;> omega

def supp (x : W n) (i : Fin n) := x i≠0

theorem common {G : Wheel n} (_vx : V n 1 x) (vy : V n 1 y)
    (u : Up x y) (o : q%2=1) (p : Nat)
    (orient : Flat x ∨ MonoSupport G y → p%2=0) :
    ∃ z, Port G (supp x) x z q ∧ Port G (supp y) y z q ∧ wt (plus z x)%2=p%2 := by
  obtain ⟨i,e,k⟩ := u
  have xi : x i=0 := by have := (vy i).1;omega
  have yi : y i=1 := by omega
  have zero : (wt x+p)%2=0 →
      ∃ z, Port G (supp x) x z q ∧ Port G (supp y) y z q ∧ wt (plus z x)%2=p%2 := by
    intro g;exact ⟨_,Port.zero _ _ _ _,Port.zero _ _ _ _,by rw [wPlus,wtK];simp;omega⟩
  by_cases z : (wt x+p)%2=0
  · exact zero z
  have nonzero : ∃ j, supp x j := by
    apply byContradiction;intro h
    have eq : x=K 0 := funext (fun j => byContradiction (fun r => h ⟨j,r⟩))
    have op := orient (.inl (by rw [eq];exact fun _ _ => rfl))
    simp [eq,wtK,op] at z
  rcases G.sep i (by omega : x i≠y i) k with f|f
  · obtain ⟨H,inc,sur⟩ := G.sub y
    let B := fun j => supp y j ∧ ¬H.Orb i j
    have spare : ∃ j, B j := by
      apply byContradiction;intro c
      have orbit : ∀ j, supp y j ↔ H.Orb i j := by
        intro j
        refine ⟨fun h => byContradiction (fun w => c ⟨j,h,w⟩),?_⟩
        rintro ⟨a,rfl⟩;obtain ⟨b,t,r⟩ := inc a
        unfold supp;rw [r,t,yi];omega
      have mono : MonoSupport G y := by
        intro a b va vb
        obtain ⟨s,rfl⟩ := (orbit a).mp va
        obtain ⟨t,rfl⟩ := (orbit b).mp vb
        obtain ⟨d,fix,eq⟩ := inc (t+(H.h-s%H.h))
        exact ⟨d,fix,by rw [←eq,H.add,H.cancel]⟩
      have op := orient (.inr mono)
      have eq : y=mark (H.Orb i) 1 := by
        funext j
        have := (vy j).1
        by_cases r : supp y j
        · rw [mark,if_pos ((orbit j).mp r)]
          unfold supp at r;omega
        rw [mark,if_neg (fun h => r ((orbit j).mpr h))]
        unfold supp at r;omega
      have a := wtUp (show Up x y from ⟨i,e,k⟩)
      rw [eq,wtMark,H.sz,Nat.mul_one] at a
      have := H.odd;omega
    obtain ⟨j,w⟩ := spare
    have st : H.Stable B := by
      intro a j
      obtain ⟨b,t,r⟩ := inc a
      unfold B
      rw [H.stable i a j,r];simp [supp,t j]
    obtain ⟨r,cr,pr⟩ := H.par st j w o (wt x+p)
    refine ⟨r,⟨?_,fun a g j => by rw [f a g j],cr.2.2⟩,⟨?_,?_,cr.2.2⟩,by rw [wPlus];omega⟩
    · intro j
      refine ⟨(cr.1 j).1,?_⟩
      intro h
      obtain ⟨a,d⟩ := (cr.1 j).2 h
      have ne : j≠i := fun e => d (e.symm ▸ H.orb i)
      unfold supp;rw [k _ ne];exact a
    · exact fun j => ⟨(cr.1 j).1,fun h => ((cr.1 j).2 h).1⟩
    intro a g j;obtain ⟨b,t⟩ := sur a g;rw [←t];exact cr.2.1 _ _
  obtain ⟨j,v⟩ := nonzero
  obtain ⟨r,cr,pr⟩ := Port.pick (G:=G) (x:=x) (A:=supp x) (fun a g j => by simp [supp,g j])
    j v o (wt x+p)
  refine ⟨r,cr,⟨?_,fun a g j => by rw [f a g j],cr.2.2⟩,by rw [wPlus];omega⟩
  intro j
  refine ⟨(cr.1 j).1,?_⟩
  intro h
  have a := (cr.1 j).2 h
  unfold supp at *
  by_cases b : j=i
  · rw [b,yi];omega
  rw [←k _ b];exact a

theorem positiveLift (b : OddPath q) (p : q%2=1) : OddPath (q+1) := by
  intro n h o
  let G := full h o
  let F := positive q
  let port := fun i x w => ∃ z, Port G (supp x) x z q ∧ wt w%2=i ∧ w=plus z x
  let entry := fun x w => (x=K 0 ∧ w=K 0) ∨ port 1 x w
  apply F.lift h o (binary h o) entry (port 0)
  · exact .inl ⟨rfl,rfl⟩
  · have a : Port G (supp (K 1)) (K 1) (K q) q := by
      exact ⟨fun i => ⟨Nat.le_refl _,fun _ => by simp [supp,K]⟩,fun _ _ _ => rfl,fun _ => .inr rfl⟩
    exact ⟨_,a,by rw [wtK,Nat.mul_mod,o];omega,rfl⟩
  · intro x y vx vy r
    rcases r.1.1 with a|a
    · obtain ⟨z,pz,pt,ez⟩ := common (G:=G) vx vy a p 0 (fun _ => rfl)
      have step : Up (plus z x) (plus z y) := by rw [plusComm z x,plusComm z y];exact a.plusR z
      have := wtUp step
      exact ⟨_,_,⟨z,pz,ez,rfl⟩,.inr ⟨z,pt,by omega,rfl⟩,⟨.inl step,fun _ => step⟩⟩
    have no : ¬ Up x y := fun t => by have := wtUp t;have := wtUp a;omega
    have nf : ¬(Flat x ∨ Flat y) := fun t => no (r.1.2 t)
    obtain ⟨z,pt,pz,et⟩ := common (G:=G) vy vx a p 1
      (fun t => (no (t.elim (fun u => r.1.2 (.inr u)) r.2)).elim)
    have step : Up (plus z y) (plus z x) := by rw [plusComm z x,plusComm z y];exact a.plusR z
    have := wtUp step
    exact ⟨_,_,⟨z,pz,by omega,rfl⟩,.inr ⟨z,pt,et,rfl⟩,
      ⟨.inr step,fun e => (nf (e.imp (F.force vx pz.1) (F.force vy pt.1))).elim⟩⟩
  rintro x u _ v (⟨rfl,rfl⟩|⟨z,pz,ez,rfl⟩) ⟨t,pt,et,rfl⟩
  · have eq : t=K 0 := funext (fun i => byContradiction (fun ne => ((pt.1 i).2 ne) rfl))
    rw [eq,show plus (K (n:=n) 0) (K 0)=K 0 by rfl]
    refine ⟨[K 0],.one _,?_,by simp,?_⟩
    · intro w m
      rw [List.mem_singleton.mp m];exact ⟨fun _ => ⟨Nat.zero_le _,fun _ => trivial⟩,rfl⟩
    rintro w ⟨_,e⟩
    have we : w=K 0 := by
      funext i
      have z := congrFun e i
      change (if w i=0 then 0 else 1)=0 at z
      split at z
      · assumption
      contradiction
    rw [we];exact ⟨_,by simp,G.rflR _⟩
  rw [wPlus] at ez et
  apply F.fib h o v b p pz pt (by omega)
  intro f
  have a : ∀ i, x i=1 := by
    intro i
    have := (v i).1
    apply byContradiction;intro g
    have eq : x=K 0 := funext (fun j => by rw [f j i];unfold K;omega)
    have eq' : z=K 0 := funext (fun j => byContradiction (fun ne => ((pz.1 j).2 ne) (congrFun eq j)))
    simp [eq,eq',wtK] at ez
  have e : x=K 1 := funext a
  have op : wt x%2=1 := by rw [e,oddK o rfl]
  refine ⟨?_,?_,fun i => show x i≠0 by rw [a];omega⟩
  · rcases pz.extreme f with g|g
    · exact g
    have : wt z%2=1 := by rw [g,oddK o p]
    omega
  rcases pt.extreme f with g|g
  · rw [g,wtK] at et;simp at et;omega
  exact g

theorem alphabets (q : Nat) (p : 1≤q) : OddPath q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases a : q=1
    · rw [a];exact binaryBase
    by_cases g : q%2=0
    · have t : OddPath (q-1+1) := positiveLift (ih (q-1) (by omega) (by omega)) (by omega)
      rw [show q-1+1=q by omega] at t; exact t
    have t : OddPath (2*(q/2)+1) := pairLift (ih (q/2) (by omega) (by omega))
    rw [show 2*(q/2)+1=q by omega] at t; exact t

theorem allOdd (h : 0<n) (o : n%2=1) (b : Nat) (v : 2≤b) :
    Tour (Valid (U n) (b-1)) (full h o).R Rise (K 0) (K (b-1)) :=
  alphabets (b-1) (by omega) h o
end W1

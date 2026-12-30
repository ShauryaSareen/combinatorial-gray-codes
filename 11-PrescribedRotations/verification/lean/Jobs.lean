import Locate
namespace DD.Blocks
variable {n : Nat} {x y : W} {a b : Word n} {hn : 0<n}

structure Job (n : Nat) where
  h : Nat
  m : Nat
  D : Data h
  size : 2≤m
  even : m%2=0
  len : n=(h+1)*(m+1)

def Job.before (J : Job n) := tag n J.D.A
def Job.after (J : Job n) := tag n (flip J.D.A (J.h+1) J.h)

theorem retag (hn : 0<n) (x : Word n) : tag n (R (stream hn x) (n-1))=x := by
  unfold tag;rw [rr,show n-1+1=n by omega,show R (stream hn x) n=_ from DD.periodic hn x]
  exact readback _ _

theorem jobOfJump (odd : n%2=1) (nz : Nonzero (stream hn b)) (j : Jump hn a b) :
    ∃ J : Job n, a=J.before ∧ b=J.after := by
  obtain ⟨p,h,r,sm,o,g⟩ := j
  obtain ⟨k,e⟩ := r.dvd p.px
  have kw : k%2=1 ∧ (h+1)%2=1 := by
    rw [e,Nat.mul_mod] at odd
    have A := Nat.mod_lt k (show 0<2 by omega)
    have B := Nat.mod_lt (h+1) (show 0<2 by omega)
    rcases (show k%2=0 ∨ k%2=1 by omega) with c|c
    · rw [c,Nat.mul_zero] at odd;contradiction
    rw [c,Nat.mul_one,Nat.mod_mod] at odd;exact ⟨c,odd⟩
  have hl : 2≤h := by
    apply Classical.byContradiction;intro t
    have z : h=0 := by omega
    subst h
    obtain ⟨i,f⟩ := nz.rot (DD.periodic hn b) (show n-1≤n by omega)
    rw [g] at f
    simp [P] at o
    simp [flip,loop,Nat.mod_one,o] at f
  have kl : 3≤k := by
    by_cases t : k=1
    · rw [t,Nat.mul_one] at e;omega
    omega
  obtain ⟨D,u⟩ := prepare r p.bx o hl kw.2
  refine ⟨⟨h,k-1,D,by omega,by omega,by rwa [show k-1+1=k by omega]⟩,?_,?_⟩
  · change a=tag n D.A
    rw [u,retag]
  change b=tag n (flip D.A (h+1) h)
  rw [u,←g,retag]

def Scheduled (hn : 0<n) (a b : Word n) :=
  OrbAdj hn a b ∨ ∃ J : Job n, (a=J.before ∧ b=J.after) ∨ (a=J.after ∧ b=J.before)

theorem startScheduled (hn : 0<n) (odd : n%2=1) (a b : Word n)
    (h : Next n (stream hn a) (stream hn b)) : Scheduled hn a b := by
  by_cases g : Nonzero (stream hn a)
  · rcases startEdge hn a b h with u|u|u
    · exact Or.inl u
    · obtain ⟨J,c,d⟩ := jobOfJump odd (nzAbove h.lt) u
      exact Or.inr ⟨J,Or.inl ⟨c,d⟩⟩
    obtain ⟨J,c,d⟩ := jobOfJump odd g u
    exact Or.inr ⟨J,Or.inr ⟨d,c⟩⟩
  left
  refine ⟨0,0,?_⟩
  rw [rot_nil,rot_nil]
  apply forward h
  intro i _ _ _
  have z : ∀ j, P (stream hn a) j=false := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have B : stream hn a j=false := Bool.eq_false_iff.mpr (fun t => g ⟨j,t⟩)
      rw [P,ih,B];rfl
  exact z i

theorem jobRoute (hn : 0<n) (odd : n%2=1) :
    ∃ l a b, Ordered hn l ∧ Spans hn 0 l ∧ Route (Scheduled hn) a l b := by
  obtain ⟨l,m,s,w⟩ := brgc hn
  let L := l.map (takeBits n)
  have mem : ∀ b, b ∈ L ↔ Small (stream hn b) := by
    intro b
    rw [show L=l.map (takeBits n) from rfl,List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩
      rw [periodic_take hn ((m x).mp h).1]
      exact ((m x).mp h).2
    exact fun h => ⟨_,(m _).mpr ⟨DD.periodic hn b,h⟩,readback hn b⟩
  have sorted : L.Pairwise (fun a b => value (stream hn a) n < value (stream hn b) n) := by
    unfold L
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ s
    intro a b ha hb lt
    rwa [periodic_take hn ((m _).mp ha).1,periodic_take hn ((m _).mp hb).1]
  have cov : ∀ a : Word n, rep hn a ∈ L.map (rep hn) := by
    intro a
    obtain ⟨i,_,e,t⟩ := rep_spec hn a
    exact List.mem_map.mpr ⟨rot hn a i,(mem _).mpr (by rwa [stream_rot,←e]),rep_rot _⟩
  have ne : L≠[] := by
    intro h
    have C := cov (fun _ => false)
    simp [h] at C
  have edges : Walk (Scheduled hn) L := by
    intro a b u v eq
    obtain ⟨p,q,r,t,z⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x,y,rfl,rfl,f⟩ := List.map_eq_cons_iff.mp z
    obtain ⟨c,d,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp f
    have g := w x c p d r
    apply startScheduled hn odd
    rwa [periodic_take hn g.px,periodic_take hn g.py]
  obtain ⟨a,b,z⟩ := routeOfWalk ne edges
  refine ⟨L,a,b,⟨mem,sorted⟩,⟨?_,?_,fun x _ => cov x⟩,z⟩
  · change (L.map (rep hn)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ sorted
    intro a b ha hb lt eq
    have F : ∀ x, x∈L → rep hn x=stream hn x := by
      intro x v
      simpa using rep_eq hn x 0 (by simpa using (mem x).mp v)
    rw [F a ha,F b hb] at eq
    rw [eq] at lt;omega
  intro a _
  refine ⟨Nat.zero_le _,?_⟩
  simpa using (List.length_filter_le a (List.finRange n))

theorem jobReduction (hn : 0<n) (odd : n%2=1)
    (build : ∀ l a b, Ordered hn l → Route (Scheduled hn) a l b →
      ∃ keep, Plan l a b (OrbAdj hn) keep (Scheduled hn)) :
    ∃ l, Code hn l := by
  obtain ⟨l,a,b,O,S,R⟩ := jobRoute hn odd
  obtain ⟨_,plan⟩ := build l a b O R
  exact P17_from_plan S R plan
end DD.Blocks

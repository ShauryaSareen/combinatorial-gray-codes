import Narrow
open DD BandFlow
namespace OddOrbit
variable {n : Nat} {hn : 0<n} {x y z : Word n}

def delta (x y : Word n) : Word n := fun i => x i ^^ y i
def gap (x y : Word n) := weight (delta x y)
def Step (hn : 0<n) (x y : Word n) := Edge (stream hn x) (stream hn y) n

theorem Step.back (h : Step hn x y) : Step hn y x := by
  obtain ⟨i,l,u,v⟩ := h
  exact ⟨i,l,Ne.symm u,fun j g k => (v j g k).symm⟩

theorem Step.spin (h : Step hn x y) (j : Nat) :
    Step hn (rot hn x j) (rot hn y j) := by
  unfold Step
  rw [stream_rot,stream_rot]
  exact rotate_one (periodic hn _) (periodic hn _) h j

theorem gap_self (x : Word n) : gap x x=0 := by simp [gap,weight,delta]
theorem Step.count (h : Step hn x y) (w : Word n) :
    gap w x+1=gap w y ∨ gap w y+1=gap w x := by
  obtain ⟨i,rfl⟩ := bitRecover h
  have c : delta w (changeBit x i) = changeBit (delta w x) i := by
    funext j
    by_cases e : j=i
    · subst j;cases h : x i <;> cases g : w i <;> simp [delta,changeBit,h,g]
    simp [delta,changeBit,e]
  unfold gap
  rw [c]
  have := changeWeight (delta w x) i
  cases e : delta w x i
  · exact .inl (this.2 e)
  · exact .inr (this.1 e)

theorem short_period {v : Word n} (bad : ¬Free hn v) :
    ∃ t, 0<t ∧ t<n ∧ rot hn v t=v := by
  unfold Free at bad
  apply Classical.byContradiction; intro no
  apply bad
  exact fun i l g => Classical.byContradiction fun e => no ⟨i,by omega,l,g⟩

theorem rotated (bad : ¬Free hn x) (k : Nat) : ¬Free hn (rot hn x k) := by
  obtain ⟨s,u,l,e⟩ := short_period bad
  intro f
  have := f s l (by rw [rot_add,Nat.add_comm,←rot_add,e])
  omega

theorem rigid (odd : n%2=1) (bad : ¬Free hn (delta x y))
    (l : gap x y≤2 ∨ gap x y=4) : x=y := by
  obtain ⟨d,g,h,k⟩ := repeats bad
  have a : weight (delta x y)=0 := by
    unfold gap at l
    apply Classical.byContradiction; intro b
    have u := Nat.le_of_dvd (show 0<weight (delta x y) by omega) k
    have e : d=2 ∨ d=3 ∨ d=4 := by omega
    rcases e with rfl|rfl|rfl <;> omega
  funext i
  apply Classical.byContradiction; intro b
  have q : i∈(List.finRange n).filter (delta x y) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    unfold delta
    cases h1 : x i <;> cases h2 : y i <;> simp_all
  have := List.length_pos_of_mem q
  unfold weight at a
  omega

theorem both {s : Nat} (u : 0<s) (l : s<n)
    (a : rot hn x s=x) (b : rot hn y s=y) : ¬ Free hn (delta x y) := by
  intro f
  have := f s l (show delta (rot hn x s) (rot hn y s)=delta x y by rw [a,b])
  omega

/-- On odd length, two periodic words joined by a one- or two-step walk coincide.
    No assumption is made about the gcd of the two stabilizer orders. -/
theorem separate (odd : n%2=1) (px : ¬Free hn x) (py : ¬Free hn y)
    (close : Step hn x y ∨ ∃ z, Step hn x z ∧ Step hn z y) : x=y := by
  obtain ⟨s,u,l,a⟩ := short_period px
  obtain ⟨t,v,k,b⟩ := short_period py
  have q : gap x y≤2 ∧ (gap x (rot hn x t)≤2 ∨ gap x (rot hn x t)=4) := by
    have h0 := gap_self x
    rcases close with h|⟨w,h,g⟩
    · have h1 := h.count x
      have h2 := (h.spin t).count x
      rw [b] at h2
      omega
    have h1 := h.count x
    have h2 := g.count x
    have h3 := (g.spin t).count x
    rw [b] at h3
    have h4 := (h.spin t).count x
    omega
  have c : rot hn (rot hn x t) s=rot hn x t := by rw [rot_add,Nat.add_comm,←rot_add,a]
  have e := rigid odd (both u l a c) q.2
  exact rigid odd (both v k e.symm b) (.inl q.1)

/-- No quotient edge joins two short orbits. -/
theorem free_neighbor (odd : n%2=1) (px : ¬Free hn x) (g : OrbAdj hn x y) : Free hn y := by
  obtain ⟨i,j,h⟩ := g
  apply Classical.byContradiction; intro py
  have eq := separate odd (rotated px i) (rotated py j) (.inl h)
  rw [eq] at h
  obtain ⟨_,_,ne,_⟩ := h
  exact ne rfl

/-- The periodic centers adjacent to a fixed word coincide even before quotienting. -/
theorem unique_neighbor (odd : n%2=1) (px : ¬Free hn x) (py : ¬Free hn y)
    (g : OrbAdj hn z x) (h : OrbAdj hn z y) : rep hn x=rep hn y := by
  obtain ⟨i,p⟩ := align g 0
  obtain ⟨j,q⟩ := align h 0
  have a : Step hn (rot hn z 0) (rot hn x i) := (Check.oneEdge n).2 p
  have b : Step hn (rot hn z 0) (rot hn y j) := (Check.oneEdge n).2 q
  have e := separate odd (rotated px i) (rotated py j) (.inr ⟨_,a.back,b⟩)
  rw [←rep_rot (a:=x) i,e,rep_rot]

theorem only_flip (odd : n%2=1) (py : ¬Free hn y) {i j : Fin n}
    (a : i∈hits hn x y) (b : j∈hits hn x y) : i=j := by
  obtain ⟨k,_,p⟩ := rep_rel (memHits.mp a).symm
  obtain ⟨l,_,q⟩ := rep_rel (memHits.mp b).symm
  have c := rotated py k
  have d := rotated py l
  rw [p] at c
  rw [q] at d
  have f : Step hn x (changeBit x i) := bitEdge hn x i
  exact uniqueBit x (separate odd c d (.inr ⟨x,f.back,bitEdge hn x j⟩))

theorem sum_xor (x y : Word n) :
    ∃ b, gap x y + 2*b = weight x + weight y := by
  unfold gap weight
  generalize List.finRange n = L
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons i L ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨if x i && y i then b+1 else b,?_⟩
    simp only [List.filter_cons,delta] at h ⊢
    rcases Bool.eq_false_or_eq_true (x i) with ex|ex <;> rcases Bool.eq_false_or_eq_true (y i) with ey|ey <;> simp [ex,ey] <;> omega

/-- Distinct periodic words have Hamming distance at least three. -/
theorem distance (odd : n%2=1) (px : ¬Free hn x) (py : ¬Free hn y)
    (ne : x≠y) : 3 ≤ gap x y := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨s,a,b,u⟩ := short_period px
  obtain ⟨t,c,d,v⟩ := short_period py
  have eq : delta (delta x y) (rot hn (delta x y) t) = delta x (rot hn x t) := by
    have q : rot hn (delta x y) t=delta (rot hn x t) (rot hn y t) := rfl
    rw [q,v]
    funext i
    simp [delta,Bool.xor_left_comm,Bool.xor_comm]
  obtain ⟨m,h⟩ := sum_xor (delta x y) (rot hn (delta x y) t)
  unfold gap at h short
  rw [wt_rot,eq] at h
  have e : rot hn (rot hn x t) s=rot hn x t := by rw [rot_add,Nat.add_comm,←rot_add,u]
  have g := rigid odd (both a b u e) (by unfold gap;omega)
  exact ne (rigid odd (both c d g.symm v) (.inl (by unfold gap;omega)))

/-- Flips at a periodic vertex coincide precisely within a stabilizer orbit. -/
theorem flip_classes (odd : n%2=1) (px : ¬Free hn x) (i j : Fin n) :
    rep hn (changeBit x i) = rep hn (changeBit x j) ↔
    ∃ d, d<n ∧ rot hn x d=x ∧ shift hn d j=i := by
  constructor
  · intro e
    obtain ⟨d,l,q⟩ := rep_rel e
    have a : Step hn x (changeBit x i) := bitEdge hn x i
    have h := a.spin d
    rw [q] at h
    have f : Step hn x (changeBit x j) := bitEdge hn x j
    have g := separate odd (rotated px d) px (.inr ⟨_,h,f.back⟩)
    refine ⟨d,l,g,?_⟩
    have p := congrFun q j
    have z := congrFun g j
    change changeBit x i (shift hn d j)=changeBit x j j at p
    change x (shift hn d j)=x j at z
    apply Classical.byContradiction; intro ne
    simp [changeBit,ne,z] at p
  rintro ⟨d,_,g,u⟩
  have h : rot hn (changeBit x i) d = changeBit x j := by
    funext k
    have q : shift hn d k=i ↔ k=j := by
      rw [←u]
      constructor
      · intro e
        simpa only [shift_cancel] using congrArg (shift hn (n-d%n)) e
      · rintro rfl; rfl
    have v : x (shift hn d k)=x k := congrFun g k
    change changeBit x i (shift hn d k)=changeBit x j k
    simp only [changeBit,q,v]
  exact (rep_rot (a:=changeBit x i) (hn:=hn) d).symm.trans (congrArg (rep hn) h)

end OddOrbit
#print axioms OddOrbit.separate
#print axioms OddOrbit.free_neighbor
#print axioms OddOrbit.unique_neighbor
#print axioms OddOrbit.only_flip
#print axioms OddOrbit.distance
#print axioms OddOrbit.flip_classes

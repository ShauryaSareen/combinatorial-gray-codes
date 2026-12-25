import Same
namespace DD.Blocks
variable {n i j : Nat} {x y : W} {l : List (Word n)} {hn : 0<n}

def tag (n : Nat) (x : W) := takeBits n (R x 1)

theorem tagStream (hn : 0<n) (p : Per x n) : stream hn (tag n x)=R x 1 :=
  periodic_take hn (p.rot _)

theorem untag (hn : 0<n) (p : Per x n) : R (stream hn (tag n x)) (n-1)=x := by
  rw [tagStream hn p,rr,show 1+(n-1)=n by omega];exact p

theorem taggedEdge (hn : 0<n) (p : Per x n) (q : Per y n)
    (a : Edge (R x i) (R y j) n) : OrbAdj hn (tag n x) (tag n y) := by
  refine ⟨n-1+i,n-1+j,?_⟩
  rw [stream_rot,stream_rot,←rr,←rr (stream hn (tag n y)),untag hn p,untag hn q];exact a

theorem taggedDirect (hn : 0<n) (p : Per x n) (q : Per y n) (a : Edge x y n) :
    OrbAdj hn (tag n x) (tag n y) := taggedEdge (i:=0) (j:=0) hn p q (by rwa [r0,r0])

theorem tagRank (hn : 0<n) (p : Per x n) (q : Per y n)
    (a : x 0=true) (b : y 0=true) (o : y ≺ x) :
    rank hn (tag n x) < rank hn (tag n y) := by
  unfold rank
  rw [tagStream hn p,tagStream hn q]
  exact (rank_lt (p.rot _) (q.rot _) hn).mpr ((eq1 b a).shrink (oneP b) o)

theorem tight {α : Type} {l : List α} {a b : α} (r : α → Nat)
    (ord : l.Pairwise (fun x y => r x<r y)) (u : a∈l) (v : b∈l)
    (o : r a<r b) (gap : ∀ z, z∈l → r a<r z → r z<r b → False) : Link a b l := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem u
  obtain ⟨_,h,e⟩ := List.pairwise_append.mp ord
  obtain ⟨L,H⟩ := List.pairwise_cons.mp h
  rcases List.mem_append.mp v with y|y
  · have z := e b y a (by simp);omega
  rcases List.mem_cons.mp y with y|y
  · subst b;omega
  cases q with
  | nil => contradiction
  | cons z t =>
    rcases List.mem_cons.mp y with y|y
    · exact ⟨p,t,by rw [y]⟩
    exact False.elim (gap z (by simp) (L z (by simp)) ((List.pairwise_cons.mp H).1 b y))

theorem locate (ord : Ordered hn l) (step : OriginalNext n x y) (nz : Nonzero y) :
    Link (tag n x) (tag n y) l := by
  cases n with
  | zero => omega
  | succ n =>
    have s := translate step nz
    apply tight (rank hn) ord.2
    · apply (ord.1 _).mpr;rw [tagStream hn step.px];exact s.sx
    · apply (ord.1 _).mpr;rw [tagStream hn step.py];exact s.sy
    · unfold rank;rw [tagStream hn step.px,tagStream hn step.py]
      exact (rank_lt s.px s.py hn).mpr s.lt
    intro z a b c
    unfold rank at b c
    rw [tagStream hn step.px] at b
    rw [tagStream hn step.py] at c
    exact s.gap _ (DD.periodic hn z) ((ord.1 z).mp a)
      ((rank_lt s.px (DD.periodic hn z) hn).mp b) ((rank_lt (DD.periodic hn z) s.py hn).mp c)

theorem survives {m : List (Word n)} {keep : Word n → Bool}
    (ord : Ordered hn l) (step : OriginalNext n x y) (nz : Nonzero y)
    (pr : Preserves keep l m) (a : keep (tag n x)=true) (b : keep (tag n y)=true) :
    Link (tag n x) (tag n y) m := pr.2 _ _ a b (locate ord step nz)

end DD.Blocks

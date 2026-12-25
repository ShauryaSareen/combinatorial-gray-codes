import SpacedWords
import Odd
/-! Property S, part 2. The release proof of the repair (Queue, Stage, Live, PiecesAt, CutOrder, Nest, Odd),
run again on the same lists and cuts with `RepairEdge` in place of `OrbAdj`. `RepairEdge` lists the only steps the
construction can use: uncut consecutive entries of the original list and the five kinds of inserted link.
`RepairEdge.fine` checks each kind. Modules of the release are unchanged. -/
namespace DD
variable {n : Nat} {hn : 0<n} {a b : Word n}
/-- Necklace adjacency through a pair of representatives whose edge is fine. -/
def FineAdj (hn : 0<n) (a b : Word n) :=
  ∃ i j, Fine n (stream hn (rot hn a i)) (stream hn (rot hn b j))
theorem FineAdj.swap (h : FineAdj hn a b) : FineAdj hn b a := by
  obtain ⟨i,j,h⟩ := h;exact ⟨j,i,h.swap⟩
end DD
namespace DD.Steps
open DD.Blocks
section
variable {n : Nat} {hn : 0<n} {l : List (Word n)} {a b : Word n} {x y : W} {q : List (Job n)} {J K : Job n}

theorem taggedFine {i j : Nat} (hn : 0<n) (p : Per x n) (q : Per y n)
    (a : Fine n (R x i) (R y j)) : FineAdj hn (tag n x) (tag n y) := by
  refine ⟨n-1+i,n-1+j,?_⟩
  rw [stream_rot,stream_rot,←rr,←rr (stream hn (tag n y)),untag hn p,untag hn q];exact a


/-- Consecutive entries of the ordered list of all minimal words are consecutive minimal words. -/
theorem consecutive (O : Ordered hn l) (h : Link a b l) : Next n (stream hn a) (stream hn b) := by
  obtain ⟨u,v,rfl⟩ := h
  have o := O.2
  have ma := (O.1 a).mp (by simp)
  have mb := (O.1 b).mp (by simp)
  obtain ⟨_,o2,o1⟩ := List.pairwise_append.mp o
  obtain ⟨o3,o4⟩ := List.pairwise_cons.mp o2
  have o5 := (List.pairwise_cons.mp o4).1
  refine ⟨hn,DD.periodic hn a,DD.periodic hn b,ma,mb,
    (rank_lt (DD.periodic hn a) (DD.periodic hn b) hn).mp (o3 b (by simp)),?_⟩
  intro z pz sz lo hi
  have e := periodic_take hn pz
  have lo := (rank_lt (DD.periodic hn a) pz hn).mpr lo
  have hi := (rank_lt pz (DD.periodic hn b) hn).mpr hi
  have m := (O.1 (takeBits n z)).mpr (by rwa [e])
  rcases List.mem_append.mp m with m|m
  · have := o1 _ m a (by simp);rw [e] at this;omega
  rcases List.mem_cons.mp m with m|m
  · rw [←m,e] at lo;omega
  rcases List.mem_cons.mp m with m|m
  · rw [←m,e] at hi;omega
  have := o5 _ m;rw [e] at this;omega

/-- A neighbour of the zero word has no proper period. -/
theorem periodicNeighbour {d : Nat} (hn : 0<n) (z : ∀ i, x i=false) (py : Per y n)
    (d0 : 0<d) (dn : d<n) (p : Per y d) (e : Edge x y n) : False := by
  obtain ⟨r,R⟩ := py.root hn
  have := R.2.2 d d0 p
  exact noShortEdge R.1 (R.dvd py) (by omega) (by funext i;simp [DD.R,z]) R.2.1 e


/-- The steps available to the repaired list, in one direction. For a job with root length `h+1` and `m+1`
blocks, `seg` and `tailW` are the auxiliary and terminal cut ends, `before = A^k`, `after = B^k`. -/
inductive Step (hn : 0<n) : Word n → Word n → Prop where
| kept {a b} : Next n (stream hn a) (stream hn b) → ¬Jump hn a b → Step hn a b
| opening (J : Job n) : Step hn (tag n (J.D.seg (J.m+1) J.m false)) J.before
| closing (J : Job n) : Step hn (tag n (J.D.tailW J.m true)) J.after
| short (J : Job n) : J.m=2 → Step hn (tag n (J.D.seg (J.m+1) 1 false)) (tag n (J.D.tailW J.m false))
| long (J : Job n) : 4≤J.m → Step hn (tag n (J.D.seg (J.m+1) 2 true)) (tag n (J.D.tailW J.m false))
| ladder (J : Job n) (t : Nat) (b : Bool) : 0<t → t+1<J.m+1 →
    Step hn (tag n (J.D.seg (J.m+1) (t+1) b)) (tag n (J.D.seg (J.m+1) t b))

def RepairEdge (hn : 0<n) (a b : Word n) := Step hn a b ∨ Step hn b a
theorem RepairEdge.swap (h : RepairEdge hn a b) : RepairEdge hn b a := Or.symm h

/-- An unbroken consecutive pair of the original list is fine. -/
theorem keptFine (hn : 0<n) (odd : n%2=1) (h : Next n (stream hn a) (stream hn b))
    (nj : ¬Jump hn a b) : FineAdj hn a b := by
  by_cases g : Nonzero (stream hn a)
  · cases n with
    | zero => omega
    | succ k =>
      have t := restore h g
      obtain ⟨d,r⟩ := t.px.root t.pos
      have pos := r.1
      cases d with
      | zero => omega
      | succ d =>
        rcases successorClassification t r with f|f
        · refine ⟨k,k,?_⟩;rw [stream_rot,stream_rot]
          exact consecutiveFine t odd f
        exact (nj ⟨t,d,r,f⟩).elim
  have z : ∀ j, stream hn a j=false := fun j => Bool.eq_false_iff.mpr (fun t => g ⟨j,t⟩)
  have pz : ∀ j, P (stream hn a) j=false := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [P,ih,z];rfl
  have e := forward h (fun i _ _ _ => pz i)
  refine ⟨0,0,?_⟩
  rw [rot_nil,rot_nil]
  refine ⟨e,fun s => ?_,fun s => ?_⟩
  · obtain ⟨i,t⟩ := s.2.1;rw [z] at t;contradiction
  obtain ⟨_,_,_,d,d0,dn,pd⟩ := s
  exact (periodicNeighbour hn z h.py d0 dn pd e).elim

/-- Every step the construction can use is fine. -/
theorem Step.fine (odd : n%2=1) (s : Step hn a b) : FineAdj hn a b := by
  have pt : ∀ {h : Nat} (D : Data h) (m : Nat) (b : Bool), Per (D.tailW m b) ((h+1)*(m+1)) := by
    intro h D m b;unfold Data.tailW Data.term;exact DD.Blocks.periodic _
  cases s with
  | kept h nj => exact keptFine hn odd h nj
  | opening J =>
    obtain ⟨h,m,D,size,ev,rfl⟩ := J
    apply taggedFine (i:=0) (j:=0) hn (D.segPer _ _ _) (D.prim.2.1.extend (Nat.dvd_mul_right _ _))
    rw [r0,r0]
    exact ⟨D.openLink size,fun s => (D.auxNot size _ s.1).elim,fun s => D.openUp s.1⟩
  | closing J =>
    obtain ⟨h,m,D,size,ev,rfl⟩ := J
    apply taggedFine (i:=0) (j:=0) hn (pt D _ _) (D.tert m).py
    rw [r0,r0]
    exact ⟨D.closeLink size,fun s => (D.tailNot size _ s.1).elim,fun s => (D.partnerNot s.1).elim⟩
  | short J e =>
    obtain ⟨h,m,D,size,ev,rfl⟩ := J
    apply taggedFine (i:=0) (j:=0) hn (D.segPer _ _ _) (pt D _ _)
    rw [r0,r0]
    change m=2 at e;subst e
    exact ⟨D.shortLink,fun s => (D.auxNot size _ s.1).elim,fun s => (D.tailNot size _ s.1).elim⟩
  | long J l =>
    obtain ⟨h,m,D,size,ev,rfl⟩ := J
    apply taggedFine (i:=0) (j:=(h+1)*m) hn (D.segPer _ _ _) (pt D _ _)
    rw [r0]
    exact ⟨D.longLink l,fun s => (D.auxNot size _ s.1).elim,
      fun s => (D.tailNot size _ (s.1.unrot (pt D _ _) hn)).elim⟩
  | ladder J t b t0 l =>
    obtain ⟨h,m,D,size,ev,rfl⟩ := J
    apply taggedFine (i:=0) (j:=0) hn (D.segPer _ _ _) (D.segPer _ _ _)
    rw [r0,r0]
    exact ⟨D.neighbours t0 l b,fun s => (D.auxNot size _ s.1).elim,fun s => (D.auxNot size _ s.1).elim⟩
theorem RepairEdge.fine (odd : n%2=1) (h : RepairEdge hn a b) : FineAdj hn a b :=
  h.elim (Step.fine odd) (fun s => (s.fine odd).swap)

def Allow (hn : 0<n) (q : List (Job n)) (a b : Word n) :=
  RepairEdge hn a b ∨ ∃ J∈q, (a=J.before ∧ b=J.after) ∨ (a=J.after ∧ b=J.before)
theorem symmetry (hn : 0<n) (q : List (Job n)) (a b : Word n) :
    Allow hn q a b → Allow hn q b a := by
  rintro (h|⟨J,k,h⟩)
  · exact Or.inl h.swap
  exact Or.inr ⟨J,k,by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp⟩
def Local (hn : 0<n) :=
  ∀ (J : Job n) (q : List (Job n)), Sorted (J::q) → Unique (J::q) →
  ∀ l a b (m : List (Word n)), Ordered hn l → m.Perm l → Preserves (keep (J::q)) l m →
    Route (Allow hn (J::q)) a m b → Pieces (Allow hn q) (keep q) a m b

theorem scheduledPlan (step : Local hn) (ord : Ordered hn l)
    (s : Sorted q) (u : Unique q) :
    Plan l a b (RepairEdge hn) (keep q) (Allow hn q) := by
  induction q with
  | nil =>
    have e : Allow hn []=RepairEdge hn := by funext a b;simp [Allow]
    rw [e];exact .done
  | cons J q ih =>
    apply Plan.step (next:=keep q) (F:=Allow hn q) _ (symmetry hn q)
      (fun m => step J q s u l a b m ord)
      (ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2)
    intro x f
    exact more f

end

section
variable {n : Nat} {x y z : W} {J K : Job n}
structure Live (J : Job n) where
  q : List (Job n)
  a : Word n
  b : Word n
  l : List (Word n)
  orig : List (Word n)
  sort : Sorted (J::q)
  unique : Unique (J::q)
  ordered : Ordered J.jump.pos orig
  perm : l.Perm orig
  pr : Preserves (keep (J::q)) orig l
  walk : Route (Allow J.jump.pos (J::q)) a l b

namespace Live
variable (S : Live J)

noncomputable def idx (x : W) : Nat := by
  classical
  exact if h : ∃ i, At S.l i (tag n x) then Classical.choose h else 0

theorem nd : S.l.Nodup := by
  apply S.perm.symm.nodup
  exact List.Pairwise.imp (by intro a b t e;subst b;exact Nat.lt_irrefl _ t) S.ordered.2

theorem atIdx (a : Marked J x) : At S.l (S.idx x) (tag n x) := by
  have e : ∃ i, At S.l i (tag n x) := List.mem_iff_getElem.mp (S.perm.mem_iff.mpr (a.mem S.ordered))
  unfold idx;rw [dif_pos e];exact e.choose_spec

theorem on' (a : Marked J x) : keep (J::S.q) (tag n x)=true :=
  retained.mpr ⟨x,Or.inl ⟨J,by simp,a⟩,rfl⟩

theorem off (a : Marked J x) : keep S.q (tag n x)=false :=
  clearZone S.sort S.unique a.2.1 a.2.2.2

theorem monotone {i j : Nat} {u v : Word n} (a : At S.l i u) (b : At S.l j v)
    (p : keep (J::S.q) u=true) (q : keep (J::S.q) v=true) (ij : i<j) :
    rank J.jump.pos u < rank J.jump.pos v := by
  have h := S.ordered.2.filter (keep (J::S.q))
  rw [S.pr.1] at h
  exact markedPair (R:=fun a b => rank J.jump.pos a < rank J.jump.pos b) h a b p q ij

theorem cmp (a : Marked J x) (b : Marked J y) (o : y ≺ x) : S.idx x<S.idx y := by
  have u := S.atIdx a
  have v := S.atIdx b
  have t := tagRank J.jump.pos a.2.2.2 b.2.2.2 a.head b.head o
  rcases Nat.lt_trichotomy (S.idx x) (S.idx y) with r|r|r
  · exact r
  · rw [r] at u;rw [u.uniq v] at t;omega
  have := S.monotone v u (S.on' b) (S.on' a) r;omega

theorem linked (a : Marked J x) (b : Marked J y) (o : OriginalNext n x y) :
    S.idx y=S.idx x+1 := by
  obtain ⟨i,f,g⟩ := positions (survives S.ordered o ⟨0,b.head⟩ S.pr (S.on' a) (S.on' b))
  rw [(S.atIdx a).posEq f S.nd,(S.atIdx b).posEq g S.nd]

theorem silent {i j : Nat} (a : Marked J x) (b : Marked J y)
    (i0 : S.idx x≤i) (j0 : j≤S.idx y+1)
    (zone : ∀ w, y ≼ w → w ≼ x → J.D.Zone J.m w) :
    (cut S.l i j).filter (keep S.q)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro v m onv
  obtain ⟨k,l,r,A⟩ := in_cut m
  obtain ⟨w,g,rfl⟩ := retained.mp onv
  have u : keep (J::S.q) (tag n w)=true := more onv
  have ⟨pw,hw⟩ : Per w n ∧ w 0=true := by
    rcases g with ⟨K,_,m⟩|s
    · exact ⟨m.2.2.2,m.head⟩
    exact ⟨s.2.1,s.1.head s.2.2.1⟩
  have H : S.idx x<k := by
    have p := S.atIdx a
    by_cases e : S.idx x=k
    · rw [e] at p;rw [←p.uniq A,S.off a] at onv;contradiction
    omega
  have G : k<S.idx y := by
    have p := S.atIdx b
    by_cases e : S.idx y=k
    · rw [e] at p;rw [←p.uniq A,S.off b] at onv;contradiction
    omega
  have C := S.monotone (S.atIdx a) A (S.on' a) u H
  have D := S.monotone A (S.atIdx b) u (S.on' b) G
  have p : y ≼ w := fun e => Nat.lt_asymm D (tagRank J.jump.pos b.2.2.2 pw b.head hw e)
  have q : w ≼ x := fun e => Nat.lt_asymm C (tagRank J.jump.pos pw a.2.2.2 hw a.head e)
  rw [clearZone S.sort S.unique (zone w p q) pw] at onv;contradiction

end Live
namespace Live
variable (S : Live J)

abbrev E := Allow J.jump.pos S.q
noncomputable abbrev p (S : Live J) := S.idx J.D.A

theorem suffixPos : S.idx (flip J.D.A (J.h+1) J.h)=S.p+1 :=
  S.linked J.first J.last J.jump

theorem sub {i j : Nat} {a b : Word n} (v : At S.l i a) (w : At S.l j b)
    (o : i≤j) (ok : j≤S.p ∨ S.p<i) :
    Route S.E a (cut S.l i (j+1)) b := by
  apply routeCut v w o
  intro k x y l r u t
  obtain ⟨d,f,h⟩ := u.next t
  rcases S.walk.walk _ _ d f h with e|⟨K,m,c⟩
  · exact Or.inl e
  rcases List.mem_cons.mp m with g|g
  · subst K
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have b : k=S.p := u.posEq (S.atIdx J.first) S.nd
      omega
    have b : k+1=S.p := t.posEq (S.atIdx J.first) S.nd
    have c := u.posEq (S.atIdx J.last) S.nd
    rw [S.suffixPos] at c;omega
  exact Or.inr ⟨K,g,c⟩

theorem between (a : Marked J x) (b : Marked J y) (o : S.idx x≤S.idx y) (u : S.idx y≤S.p) :
    Route S.E (tag n x) (cut S.l (S.idx x) (S.idx y+1)) (tag n y) :=
  S.sub (S.atIdx a) (S.atIdx b) o (.inl u)

theorem start (a : Marked J x) (u : S.idx x≤S.p) :
    Route S.E S.a (cut S.l 0 (S.idx x+1)) (tag n x) :=
  S.sub (routeEnds S.walk).1 (S.atIdx a) (by omega) (.inl u)

theorem finish : Route S.E J.after (cut S.l (S.p+1) S.l.length) S.b := by
  have z := S.atIdx J.last
  rw [S.suffixPos] at z
  have a := z.lt
  have f := S.sub z (routeEnds S.walk).2 (by omega) (Or.inr (by omega))
  rw [show S.l.length-1+1=S.l.length by omega] at f;exact f

theorem link {a b : Word n} (e : Step J.jump.pos a b) : S.E a b := Or.inl (Or.inl e)

theorem sym {a b : Word n} (e : S.E a b) : S.E b a := symmetry _ _ _ _ e

end Live
end

namespace Live
section
variable {h m t u : Nat} {D : Data h} {size : 2≤m} {ev : m%2=0}
local notation (name := StepsTokenJ) "J" => Job.mk h m D size ev rfl
local notation (name := StepsTokenN) "N" => (h+1)*(m+1)
local notation (name := StepsTokenX) "X" => D.seg (m+1)
local notation (name := StepsTokenT) "T" => D.tailW m
local notation (name := StepsTokenU) "U" => X m false
local notation (name := StepsTokenV) "V" => X (m-1) false

theorem termMark (b : Bool) : Marked J (T b) := by
  have c := D.tCut size
  have l := (D.tert m).lt.tr (D.tAhead size)
  cases b
  · exact ⟨.inr (.inl ⟨_,rfl⟩),.terminal l.le c.lt.le,c.by',c.py⟩
  exact ⟨.inr (.inl ⟨_,rfl⟩),.terminal (l.tr c.lt).le (irr _),c.bx,c.px⟩

theorem longMark (l : 4≤m) (a : 2≤t) (b : Bool) : Marked J (X t b) := by
  have r : Data.run (m+1) t b 1=false := by simp [Data.run,show ¬t≤1 by omega,show m≠1 by omega]
  exact ⟨.inr (.inr ⟨_,_,.inl a,rfl⟩),.long l _ _ r r (irr _) (irr _),
    D.segBig (by omega) _ _,D.segPer _ _ _⟩

theorem zeroMarks : Marked J U ∧ Marked J V := by
  have c := D.firstCut size ev
  by_cases e : m=2
  · exact ⟨⟨.inr (.inr ⟨_,_,.inr e,rfl⟩),.short e c.lt.le (irr _),c.bx,c.px⟩,
      ⟨.inr (.inr ⟨_,_,.inr e,rfl⟩),.short e (irr _) c.lt.le,c.by',c.py⟩⟩
  exact ⟨longMark (by omega) size _,longMark (by omega) (by omega) _⟩

theorem zeroPos (S : Live J) : S.idx V=S.idx U+1 := S.linked zeroMarks.1 zeroMarks.2 (D.firstCut size ev)
theorem termPos (S : Live J) : S.idx (T false)=S.idx (T true)+1 :=
  S.linked (termMark _) (termMark _) (D.tCut size)
theorem jumpPos (S : Live J) : S.idx (T false)<S.p := S.cmp (termMark _) (J).first (D.tAhead size)
theorem priorTerm (S : Live J) {b : Bool} (a : Marked J (X t b)) : S.idx (X t b)<S.idx (T true) :=
  S.cmp a (termMark _) (D.auxAhead size _)

theorem evenPos (S : Live J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=0) :
    S.idx (X t false)=S.idx (X t true)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem oddPos (S : Live J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=1) :
    S.idx (X t true)=S.idx (X t false)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem evenLt (S : Live J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=0) (c d : Bool) :
    S.idx (X t c)<S.idx (X u d) := by
  have e := D.earlier a r v c d
  rw [if_pos b] at e
  exact S.cmp (longMark l a _) (longMark l (by omega) _) e

theorem oddLt (S : Live J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=1) (c d : Bool) :
    S.idx (X u d)<S.idx (X t c) := by
  have e := D.earlier a r v c d
  rw [if_neg (by omega)] at e
  exact S.cmp (longMark l (by omega) _) (longMark l a _) e

theorem silentAux (S : Live J) {b c : Bool} (l : 4≤m) (a : 2≤t) (r : 2≤u) :
    (cut S.l (S.idx (X t b)) (S.idx (X u c)+1)).filter (keep S.q)=[] := by
  apply S.silent (longMark l a b) (longMark l r c) (by omega) (by omega)
  intro w lo hi
  apply Data.Zone.long l _ _ _ _ lo hi <;> simp [Data.run,show ¬t≤1 by omega,show ¬u≤1 by omega,show m≠1 by omega]

theorem silentTerm (S : Live J) : (cut S.l (S.idx (T false)) (S.p+1)).filter (keep S.q)=[] := by
  apply S.silent (termMark false) (J).first (by omega) (by exact Nat.le_refl _)
  intro w lo hi
  exact .terminal ((J).jump.lt.le.tr lo) (hi.tr (D.tCut size).lt.le)
set_option maxHeartbeats 1800000
theorem nested {t : Nat} (S : Live J) (l : 4≤m) (a : 2≤t) (lim : t+2≤m) (e : t%2=0)
    (w : W) (mw : Marked J w) (last : S.idx w<S.p)
    (below : ∀ u, t<u → u≤m → ∀ b, S.idx (X u b)<S.idx w) :
    Guarded S.E (keep S.q) (tag N U) (cut S.l (S.idx (X t false)) (S.idx w+1)) (tag N w) := by
  have p := longMark (D:=D) (size:=size) (ev:=ev) l a false
  by_cases g : t+2=m
  · have o := S.evenLt l a (show t<m by omega) (Nat.le_refl m) e false false
    have r := below (m-1) (by omega) (by omega) false
    have marked : Marked J U ∧ Marked J V := zeroMarks
    have j := S.zeroPos
    have left := S.between p marked.1 (Nat.le_of_lt o) (by omega)
    have right := S.between marked.2 mw (Nat.le_of_lt r) (Nat.le_of_lt last)
    have link : S.E (tag N V) (tag N (X t false)) := by
      rw [show m-1=t+1 by omega]
      exact S.link (.ladder J t false (by omega) (show t+1<m+1 by omega))
    have link := S.sym link
    have z := Guarded.base left link right (S.silentAux l a (by omega)) (S.off marked.1) (S.off mw)
    rw [←j,cut_join S.l (by omega) (by omega)] at z
    exact z
  have v : t+4≤m := by omega
  have m1 : Marked J (X (t+1) false) := longMark l (by omega) _
  have m2 : Marked J (X (t+1) true) := longMark l (by omega) _
  have m3 : Marked J (X (t+2) true) := longMark l (by omega) _
  have j := below (t+1) (by omega) (by omega) false
  have k := below (t+1) (by omega) (by omega) true
  have f := below (t+2) (by omega) (by omega) true
  have d := S.evenLt l a (show t<t+2 by omega) (by omega) e false true
  have b := S.oddPos l (show 2≤t+1 by omega) (by omega) (by omega)
  have c := S.evenPos l (show 2≤t+2 by omega) (by omega) (by omega)
  have left := S.between p m3 (Nat.le_of_lt d) (by omega)
  have right := S.between m2 mw (Nat.le_of_lt k) (Nat.le_of_lt last)
  have link1 := S.link (.ladder J t false (by omega) (show t+1<m+1 by omega))
  have link2 := S.link (.ladder J (t+1) true (by omega) (show t+1+1<m+1 by omega))
  have ord : ∀ u, t+1<u → u≤m → ∀ b, S.idx (X u b)<S.idx (X (t+1) false) :=
    fun u r h b => S.oddLt l (by omega) r h (by omega) false b
  have u := ord (t+2) (by omega) (by omega) false
  have sub := S.nested l (show 2≤t+2 by omega) v (by omega) _ m1 (by omega)
    (fun i r h => ord i (by omega) h)
  rw [c] at sub
  rw [b] at right
  have cl : ((cut S.l (S.idx (X t false)) (S.idx (X (t+2) true)+1)) ++
      cut S.l (S.idx (X (t+2) true)+1) (S.idx (X (t+1) false)+1)).filter (keep S.q)=[] := by
    rw [cut_join S.l (by omega) (by omega)];exact S.silentAux l a (by omega)
  have z := Guarded.wrap (fromGuard sub) left right link1 link2 cl (S.off mw)
  rw [cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega)] at z
  exact z
termination_by m-t
decreasing_by omega
set_option maxHeartbeats 1600000
theorem patched (S : Live J) :
    Pieces S.E (keep S.q) S.a S.l S.b := by
  have z : Marked J U ∧ Marked J V := zeroMarks
  have a : Marked J (T true) := termMark _
  have b : Marked J (T false) := termMark _
  have t := S.termPos
  have j := S.jumpPos
  have eqp : S.idx (J).D.A=S.p := rfl
  have endlen : S.p+1<S.l.length := by
    rw [←S.suffixPos];exact (S.atIdx (J).last).lt
  have endpart := S.between b (J).first (by exact Nat.le_of_lt j) (Nat.le_refl _)
  have linkA := S.link (.opening J)
  have linkB := S.link (.closing J)
  by_cases small : m=2
  · have c := S.zeroPos
    have f := S.priorTerm z.2
    have start := S.start z.1 (by omega)
    have mid := S.between z.2 a (by omega) (by omega)
    have link : S.E (tag N V) (tag N (T false)) := by
      rw [show m-1=1 by omega]
      exact S.link (.short J small)
    have link := S.sym link
    have s := Pieces.three start mid endpart S.finish linkA link linkB
      (S.off z.1) (S.off a) (S.off (J).first) S.silentTerm
    rw [c,t,cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega),
      cut_join S.l (by omega) (by omega),cut_all] at s
    exact s
  have l : 4≤m := by omega
  have a1 : Marked J (X 2 true) := longMark l (by omega) _
  have a2 : Marked J (X 2 false) := longMark l (by omega) _
  have c := S.evenPos l (show 2≤2 by omega) (by omega) (by omega)
  have f := S.priorTerm a2
  have start := S.start a1 (by omega)
  have mid := S.nested l (show 2≤2 by omega) (by omega) (by omega) _ a (by omega)
    (fun _ e _ _ => S.priorTerm (longMark l (by omega) _))
  have link : S.E (tag N (X 2 true)) (tag N (T false)) := S.link (.long J l)
  have s := Pieces.large start mid endpart S.finish link (S.sym linkA) linkB
    (S.off a1) (S.off (J).first) S.silentTerm
  rw [c,t,cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega),
    cut_join S.l (by omega) (by omega),cut_all] at s
  exact s
end
end Live

section
variable {n : Nat} {a b : Word n} {l : List (Word n)}
theorem localStep {n : Nat} (hn : 0<n) : Local hn := by
  intro J q order unique l a b m O p pr r
  obtain ⟨h,k,D,z,e,rfl⟩ := J
  let S : Live (Job.mk h k D z e rfl) := ⟨q,a,b,m,l,order,unique,O,p,pr,r⟩
  exact S.patched


def Scheduled (hn : 0<n) (a b : Word n) :=
  RepairEdge hn a b ∨ ∃ J : Job n, (a=J.before ∧ b=J.after) ∨ (a=J.after ∧ b=J.before)

theorem startScheduled (hn : 0<n) (odd : n%2=1) (a b : Word n)
    (h : Next n (stream hn a) (stream hn b)) : Scheduled hn a b := by
  by_cases j : Jump hn a b
  · obtain ⟨J,c,e⟩ := jobOfJump odd (nzAbove h.lt) j
    exact Or.inr ⟨J,Or.inl ⟨c,e⟩⟩
  exact Or.inl (Or.inl (.kept h j))

theorem covered {q : List (Job n)} (hn : 0<n) (cov : Covers q) :
    Scheduled hn=Allow hn q := by
  funext a b;apply propext
  constructor
  · rintro (t|⟨J,g⟩)
    · exact Or.inl t
    obtain ⟨K,k,e⟩ := cov J
    rw [e,Job.matching e] at g
    exact Or.inr ⟨K,k,g⟩
  rintro (t|⟨J,_,g⟩)
  · exact Or.inl t
  exact Or.inr ⟨J,g⟩

/-- Repair with the untouched words recorded: every repaired step is allowed, and all words outside the
supports of the repairs keep their order and their original neighbours. -/
theorem finishFine {q : List (Job n)} {m : List (Word n)} (O : Ordered hn l)
    (s : Sorted q) (u : Unique q) (p : m.Perm l) (i : Preserves (keep q) l m)
    (r : Route (Allow hn q) a m b) :
    ∃ t, t.Perm l ∧ Route (RepairEdge hn) a t b ∧ Preserves (keep (n:=n) []) l t := by
  induction q generalizing m with
  | nil =>
    have e : Allow hn []=RepairEdge hn := by funext a b;simp [Allow]
    rw [e] at r
    exact ⟨m,p,r,i⟩
  | cons J q ih =>
    obtain ⟨t,P,R,I⟩ := perform (symmetry hn q) (localStep hn J q s u l a b m O p i r)
    exact ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2 (P.trans p)
      ((i.restrict (fun _ h => more h)).chain I) R

theorem repairedSafe (hn : 0<n) (odd : n%2=1) :
    ∃ Q P a b, Ordered hn Q ∧ Spans hn 0 Q ∧ P.Perm Q ∧ Route (RepairEdge hn) a P b ∧
      Preserves (keep (n:=n) []) Q P := by
  obtain ⟨l,_,_,O,S,R⟩ := jobRoute hn odd
  have w : Walk (Scheduled hn) l := by
    intro a b u v e
    apply startScheduled hn odd
    exact consecutive O ⟨u,v,e⟩
  obtain ⟨a,b,Z⟩ := routeOfWalk (by obtain ⟨t,e⟩ := R.cons;rw [e];simp) w
  obtain ⟨q,u,s,c⟩ := queue O
  rw [covered hn c] at Z
  obtain ⟨r,p,t,k⟩ := finishFine O s u (List.Perm.refl _) ⟨rfl,fun _ _ _ _ g => g⟩ Z
  exact ⟨l,r,a,b,O,S,p,t,k⟩

/-- The repaired list: a rearrangement of the canonical list `Q` using only steps of the construction. -/
theorem repaired (hn : 0<n) (odd : n%2=1) :
    ∃ Q P a b, Ordered hn Q ∧ Spans hn 0 Q ∧ P.Perm Q ∧ Route (RepairEdge hn) a P b := by
  obtain ⟨Q,P,a,b,o,s,p,r,_⟩ := repairedSafe hn odd
  exact ⟨Q,P,a,b,o,s,p,r⟩
end
end DD.Steps

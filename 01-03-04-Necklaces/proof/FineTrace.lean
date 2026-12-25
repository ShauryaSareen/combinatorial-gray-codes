import First
import FineRepair
/-! F1-05. The exceptional repair (`Tracked`, `First`, `ExceptionalTrace` of the r = 3 proof) run once more with
`RepairEdge` in place of `OrbAdj`. The lists, cuts and tracked words are the same; only the recorded kind of
step changes, so that every consecutive pair of the final path is a `FineAdj` pair. The modules of the r = 3
proof are unchanged. -/
namespace DD.Steps.Repair
open DD DD.Blocks DD.Blocks.Repair
variable {n : Nat} {hn : 0<n} {x y w : W} {J K : Job n} {q : List (Job n)}
variable {F : Frame n}

structure Live (F : Frame n) (J : Job n) where
  q : List (Job n)
  a : Word n
  b : Word n
  l : List (Word n)
  orig : List (Word n)
  sort : Sorted (J::q)
  unique : Unique (J::q)
  subq : ∀ K∈J::q, K∈F.q0
  ordered : Ordered J.jump.pos orig
  perm : l.Perm orig
  pr : Preserves (mark n (Pend (J::q))) orig l
  ord : orig.filter (mark n (Kept F (J::q)))=l.filter (mark n (Kept F (J::q)))
  mid : ∀ e, Ext n F.q0 e → F.mov e → [tag n F.lo,tag n e].Sublist l ∧ [tag n e,tag n F.hi].Sublist l
  walk : Route (Allow J.jump.pos (J::q)) a l b

namespace Live
variable (S : Live F J)
/-- tracked after this step -/
noncomputable abbrev kp : Word n → Bool := mark n (Full F S.q)
noncomputable def idx (x : W) : Nat := by
  classical
  exact if h : ∃ i, At S.l i (tag n x) then Classical.choose h else 0

theorem nd : S.l.Nodup := by
  apply S.perm.symm.nodup
  exact List.Pairwise.imp (by intro a b t e;subst b;exact Nat.lt_irrefl _ t) S.ordered.2

theorem atIdx (a : Marked J x) : At S.l (S.idx x) (tag n x) := by
  have e : ∃ i, At S.l i (tag n x) := List.mem_iff_getElem.mp (S.perm.mem_iff.mpr (a.mem S.ordered))
  unfold idx;rw [dif_pos e];exact e.choose_spec

theorem kept (a : Marked J x) : Kept F (J::S.q) x := Or.inl ⟨J,by simp,a⟩
theorem on' (a : Marked J x) : mark n (Kept F (J::S.q)) (tag n x)=true := marked.mpr ⟨x,S.kept a,rfl⟩

theorem off (a : Marked J x) : S.kp (tag n x)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨w,g,e⟩ := marked.mp h
  have := tagInj J.jump.pos g.data.1 a.2.2.2 e
  subst this
  exact clear S.sort S.unique (S.subq J (by simp)) a.2.1 a.2.2.2 g

theorem monotone {i j : Nat} {u v : Word n} (a : At S.l i u) (b : At S.l j v)
    (p : mark n (Kept F (J::S.q)) u=true) (q : mark n (Kept F (J::S.q)) v=true) (ij : i<j) :
    rank J.jump.pos u < rank J.jump.pos v := by
  have h := S.ordered.2.filter (mark n (Kept F (J::S.q)))
  rw [S.ord] at h
  exact markedPair (R:=fun a b => rank J.jump.pos a < rank J.jump.pos b) h a b p q ij

/-- positions in the current list of two words still in rank order -/
theorem ordAt {i j : Nat} (a : Kept F (J::S.q) x) (b : Kept F (J::S.q) y)
    (A : At S.l i (tag n x)) (B : At S.l j (tag n y)) (ij : i<j) : y ≼ x := by
  intro e
  have r := S.monotone A B (marked.mpr ⟨x,a,rfl⟩) (marked.mpr ⟨y,b,rfl⟩) ij
  have t := tagRank J.jump.pos b.full.data.1 a.full.data.1 b.full.data.2 a.full.data.2 e
  omega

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
  obtain ⟨i,f,g⟩ := positions (survives S.ordered o ⟨0,b.head⟩ S.pr
    (marked.mpr ⟨x,⟨J,by simp,a⟩,rfl⟩) (marked.mpr ⟨y,⟨J,by simp,b⟩,rfl⟩))
  rw [(S.atIdx a).posEq f S.nd,(S.atIdx b).posEq g S.nd]

theorem loK : Kept F (J::S.q) F.lo := Or.inr ⟨F.loX,F.loM⟩
theorem hiK : Kept F (J::S.q) F.hi := Or.inr ⟨F.hiX,F.hiM⟩

/-- no still-ranked tracked word lies between two marked endpoints of a zone interval -/
theorem inside {k : Nat} (a : Marked J x) (b : Marked J y)
    (zone : ∀ w, y ≼ w → w ≼ x → J.D.Zone J.m w) (g : Full F S.q w) (nm : ¬F.mov w ∨ ∃ K∈S.q, Marked K w)
    (A : At S.l k (tag n w)) (l : S.idx x<k) (r : k<S.idx y) : False := by
  have kw : Kept F (J::S.q) w := by
    rcases g with g|g
    · exact Kept.more (Or.inl g)
    rcases nm with t|t
    · exact Or.inr ⟨g,t⟩
    exact Kept.more (Or.inl t)
  exact clear S.sort S.unique (S.subq J (by simp))
    (zone w (S.ordAt kw (S.kept b) A (S.atIdx b) r) (S.ordAt (S.kept a) kw (S.atIdx a) A l)) g.data.1 g

theorem silent {i j : Nat} (a : Marked J x) (b : Marked J y)
    (i0 : S.idx x≤i) (j0 : j≤S.idx y+1)
    (zone : ∀ w, y ≼ w → w ≼ x → J.D.Zone J.m w) :
    (DD.Blocks.cut S.l i j).filter S.kp=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro v m onv
  obtain ⟨k,l,r,A⟩ := in_cut m
  obtain ⟨w,g,rfl⟩ := marked.mp onv
  have ne : ∀ {z}, Marked J z → w≠z := by
    intro z mz e
    subst e
    rw [S.off mz] at onv;contradiction
  have H : S.idx x<k := by
    have p := S.atIdx a
    by_cases e : S.idx x=k
    · rw [e] at p;exact False.elim (ne a (tagInj J.jump.pos g.data.1 a.2.2.2 (A.uniq p)))
    omega
  have G : k<S.idx y := by
    have p := S.atIdx b
    by_cases e : S.idx y=k
    · rw [e] at p;exact False.elim (ne b (tagInj J.jump.pos g.data.1 b.2.2.2 (A.uniq p)))
    omega
  by_cases mv : ¬F.mov w ∨ ∃ K∈S.q, Marked K w
  · exact S.inside a b zone g mv A H G
  have mw : F.mov w := Classical.byContradiction fun t => mv (Or.inl t)
  have ex : Ext n F.q0 w := g.resolve_left (fun t => mv (Or.inr t))
  obtain ⟨s1,s2⟩ := S.mid w ex mw
  obtain ⟨c,k1,ck,C,K1⟩ := pairAt.mp s1
  obtain ⟨k2,d,kd,K2,D⟩ := pairAt.mp s2
  rw [K1.posEq A S.nd] at ck
  rw [K2.posEq A S.nd] at kd
  -- the endpoint y is not `hi`, nor before it
  have yhi : d<S.idx y := by
    rcases Nat.lt_trichotomy d (S.idx y) with t|t|t
    · exact t
    · have e := tagInj J.jump.pos F.hiX.2.1 b.2.2.2 (D.uniq (t ▸ S.atIdx b))
      exact False.elim (F.hiX.2.2.2 J (S.subq J (by simp)) (e ▸ b.2.1))
    have u := S.ordAt (S.kept b) S.hiK (S.atIdx b) D t
    have v := S.ordAt S.loK (S.kept b) C (S.atIdx b) (by omega)
    have n1 : F.hi≠y := by
      intro e;exact F.hiX.2.2.2 J (S.subq J (by simp)) (e ▸ b.2.1)
    have n2 : y≠F.lo := by
      intro e;exact F.loX.2.2.2 J (S.subq J (by simp)) (e ▸ b.2.1)
    exact False.elim (F.cut.gap y b.2.2.2 b.2.2.1 (u.strict n1) (v.strict n2))
  exact S.inside a b zone (Or.inr F.hiX) (Or.inl F.hiM) D (by omega) yhi
end Live

namespace Live
variable (S : Live F J)

abbrev E := Allow J.jump.pos S.q
noncomputable abbrev p (S : Live F J) := S.idx J.D.A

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

namespace Live
section
variable {h m t u : Nat} {F : Frame ((h+1)*(m+1))} {D : Data h} {size : 2≤m} {ev : m%2=0}
local notation (name := FineTokenJ) "J" => Job.mk h m D size ev rfl
local notation (name := FineTokenN) "N" => (h+1)*(m+1)
local notation (name := FineTokenX) "X" => D.seg (m+1)
local notation (name := FineTokenT) "T" => D.tailW m
local notation (name := FineTokenU) "U" => X m false
local notation (name := FineTokenV) "V" => X (m-1) false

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

theorem zeroPos (S : Live F J) : S.idx V=S.idx U+1 := S.linked zeroMarks.1 zeroMarks.2 (D.firstCut size ev)
theorem termPos (S : Live F J) : S.idx (T false)=S.idx (T true)+1 :=
  S.linked (termMark _) (termMark _) (D.tCut size)
theorem jumpPos (S : Live F J) : S.idx (T false)<S.p := S.cmp (termMark _) (J).first (D.tAhead size)
theorem priorTerm (S : Live F J) {b : Bool} (a : Marked J (X t b)) : S.idx (X t b)<S.idx (T true) :=
  S.cmp a (termMark _) (D.auxAhead size _)

theorem evenPos (S : Live F J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=0) :
    S.idx (X t false)=S.idx (X t true)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem oddPos (S : Live F J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=1) :
    S.idx (X t true)=S.idx (X t false)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem evenLt (S : Live F J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=0) (c d : Bool) :
    S.idx (X t c)<S.idx (X u d) := by
  have e := D.earlier a r v c d
  rw [if_pos b] at e
  exact S.cmp (longMark l a _) (longMark l (by omega) _) e

theorem oddLt (S : Live F J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=1) (c d : Bool) :
    S.idx (X u d)<S.idx (X t c) := by
  have e := D.earlier a r v c d
  rw [if_neg (by omega)] at e
  exact S.cmp (longMark l (by omega) _) (longMark l a _) e

theorem silentAux (S : Live F J) {b c : Bool} (l : 4≤m) (a : 2≤t) (r : 2≤u) :
    (cut S.l (S.idx (X t b)) (S.idx (X u c)+1)).filter (S.kp)=[] := by
  apply S.silent (longMark l a b) (longMark l r c) (by omega) (by omega)
  intro w lo hi
  apply Data.Zone.long l _ _ _ _ lo hi <;> simp [Data.run,show ¬t≤1 by omega,show ¬u≤1 by omega,show m≠1 by omega]

theorem silentTerm (S : Live F J) : (cut S.l (S.idx (T false)) (S.p+1)).filter (S.kp)=[] := by
  apply S.silent (termMark false) (J).first (by omega) (by exact Nat.le_refl _)
  intro w lo hi
  exact .terminal ((J).jump.lt.le.tr lo) (hi.tr (D.tCut size).lt.le)
set_option maxHeartbeats 1800000
theorem nested {t : Nat} (S : Live F J) (l : 4≤m) (a : 2≤t) (lim : t+2≤m) (e : t%2=0)
    (w : W) (mw : Marked J w) (last : S.idx w<S.p)
    (below : ∀ u, t<u → u≤m → ∀ b, S.idx (X u b)<S.idx w) :
    Guarded S.E (S.kp) (tag N U) (cut S.l (S.idx (X t false)) (S.idx w+1)) (tag N w) := by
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
      cut S.l (S.idx (X (t+2) true)+1) (S.idx (X (t+1) false)+1)).filter (S.kp)=[] := by
    rw [cut_join S.l (by omega) (by omega)];exact S.silentAux l a (by omega)
  have z := Guarded.wrap (fromGuard sub) left right link1 link2 cl (S.off mw)
  rw [cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega)] at z
  exact z
termination_by m-t
decreasing_by omega
set_option maxHeartbeats 1600000
theorem patched (S : Live F J) :
    Pieces S.E (S.kp) S.a S.l S.b := by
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


theorem Live.pieces (S : Live F J) : Pieces S.E S.kp S.a S.l S.b := by
  obtain ⟨h,m,D,z,e,rfl⟩ := J
  exact S.patched

/-- one later repair -/
theorem Live.next (S : Live F J) : ∃ t, t.Perm S.l ∧ Route (Allow J.jump.pos S.q) S.a t S.b ∧
    Preserves (mark n (Full F S.q)) S.l t := perform (symmetry _ _) S.pieces

/-- all later repairs, on one path: every word outside their zones keeps its place -/
theorem finish {l m : List (Word n)} {a b : Word n} (O : Ordered hn l) (s : Sorted q) (u : Unique q)
    (sub : ∀ K∈q, K∈F.q0) (p : m.Perm l) (pr : Preserves (mark n (Pend q)) l m)
    (ord : l.filter (mark n (Kept F q))=m.filter (mark n (Kept F q)))
    (mid : ∀ e, Ext n F.q0 e → F.mov e → [tag n F.lo,tag n e].Sublist m ∧ [tag n e,tag n F.hi].Sublist m)
    (r : Route (Allow hn q) a m b) :
    ∃ t, t.Perm m ∧ Route (RepairEdge hn) a t b ∧ Preserves (mark n (Ext n F.q0)) m t := by
  induction q generalizing m with
  | nil =>
    have e : Allow hn []=RepairEdge hn := by funext a b;simp [Allow]
    rw [e] at r
    exact ⟨m,.refl _,r,rfl,fun _ _ _ _ g => g⟩
  | cons J q ih =>
    let S : Live F J := ⟨q,a,b,m,l,s,u,sub,O,p,pr,ord,mid,r⟩
    obtain ⟨t,P,R,I⟩ := S.next
    have I' : Preserves (mark n (Full F q)) m t := I
    have ex : ∀ {w}, Ext n F.q0 w → mark n (Full F q) (tag n w)=true :=
      fun {w} h => marked.mpr ⟨w,Or.inr h,rfl⟩
    obtain ⟨t',P',R',I2⟩ := ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2
      (fun K k => sub K (List.mem_cons_of_mem _ k)) (P.trans p)
      ((pr.restrict (fun _ => mark_mono fun _ ⟨K,k,g⟩ => ⟨K,List.mem_cons_of_mem _ k,g⟩)).chain
        (I'.restrict (fun _ => mark_mono fun _ => Or.inl)))
      ((filterSub (fun _ => mark_mono fun _ => Kept.more) ord).trans
        (filterSub (fun _ => mark_mono fun _ => Kept.full) I'.1))
      (fun e E M => ⟨keepPair I' (ex F.loX) (ex E) (mid e E M).1,keepPair I' (ex E) (ex F.hiX) (mid e E M).2⟩) R
    exact ⟨t',P'.trans P,R',(I'.restrict (fun _ => mark_mono fun _ h => Or.inr h)).chain I2⟩

set_option maxHeartbeats 1600000 in
/-- **Joint repair trace** at a root of length n/3. One list `t` is a genuine path through all classes and
keeps, relative to the explicit once-repaired list, the order and every adjacency of all words outside
the zones of the other jobs. -/
theorem traceThree {h : Nat} (D : Data h) (hn : 0<(h+1)*(2+1)) (odd : ((h+1)*(2+1))%2=1)
    (cu : Clear (Job.mk h 2 D (by omega) (by omega) rfl) (D.seg 3 2 false))
    (cv : Clear (Job.mk h 2 D (by omega) (by omega) rfl) (D.seg 3 1 false)) :
    ∃ pre s1 s2 post t a b, Three D hn pre s1 s2 post ∧ Spans hn 0 t ∧
      Route (RepairEdge hn) a t b ∧ t.Perm (pre++s1++s2++post) ∧
      Preserves (mark ((h+1)*(2+1)) (Clear (Job.mk h 2 D (by omega) (by omega) rfl))) (pre++s2.reverse++s1++post) t ∧
      Preserves (mark ((h+1)*(2+1)) (Safe ((h+1)*(2+1)))) (pre++s1++s2++post) t := by
  let J : Job ((h+1)*(2+1)) := Job.mk h 2 D (by omega) (by omega) rfl
  obtain ⟨o,_,_,O,Sp,R0⟩ := jobRoute hn odd
  have w0 : Walk (Scheduled hn) o := by
    intro a b u v e
    apply startScheduled hn odd
    exact consecutive O ⟨u,v,e⟩
  obtain ⟨a,b,R⟩ := routeOfWalk (by obtain ⟨t,e⟩ := R0.cons;rw [e];simp) w0
  obtain ⟨q,s,u,c⟩ := queueFrom O J rfl
  rw [covered hn c] at R
  let S : DD.Steps.Live J := ⟨q,a,b,o,o,s,u,O,.refl _,⟨rfl,fun _ _ _ _ g => g⟩,R⟩
  have z : Marked J (D.seg 3 2 false) ∧ Marked J (D.seg 3 1 false) := DD.Steps.Live.zeroMarks
  have ta : Marked J (D.tailW 2 true) := DD.Steps.Live.termMark _
  have tb : Marked J (D.tailW 2 false) := DD.Steps.Live.termMark _
  have t := S.termPos
  have j := S.jumpPos
  have eqp : S.idx J.D.A=S.p := rfl
  have endlen : S.p+1<o.length := by
    have := (S.atIdx J.last).lt
    rwa [S.suffixPos] at this
  have c0 := S.zeroPos
  have f := S.priorTerm z.2
  change S.idx (D.seg 3 1 false)=S.idx (D.seg 3 2 false)+1 at c0
  change S.idx (D.seg 3 1 false)<_ at f
  have start := S.start z.1 (by omega)
  have mid := S.between z.2 ta (by omega) (by omega)
  have part := S.between tb J.first (by exact Nat.le_of_lt j) (Nat.le_refl _)
  have fin := S.finish
  have l1 := S.link (.opening J)
  have l2 := S.sym (S.link (.short J rfl))
  have l3 := S.link (.closing J)
  obtain ⟨r,p⟩ := repairThree (symmetry hn q) start mid part fin l1 l2 l3
  generalize ei : S.idx (D.seg 3 2 false)=i at *
  generalize ek : S.idx (D.tailW 2 true)=k at *
  have ll : S.l=o := rfl
  rw [ll] at start mid part fin r p
  have t' : S.idx (D.tailW 2 false)=k+1 := t
  rw [c0] at mid r p
  rw [t'] at part r p
  change Route (DD.Steps.Allow hn q) S.a (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
    DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length) S.b at r
  change (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
    DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length).Perm (DD.Blocks.cut o 0 (i+1)++
    DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (k+1) (S.p+1)++DD.Blocks.cut o (S.p+1) o.length) at p
  have pp : S.idx J.D.A=S.p := rfl
  have f' : i+1<k := by
    have : S.idx (D.seg 3 1 false)<k := f
    omega
  have j' : k+1<S.p := by
    have : S.idx (D.tailW 2 false)<S.p := j
    omega
  have whole : DD.Blocks.cut o 0 (i+1)++DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (k+1) (S.p+1)++
      DD.Blocks.cut o (S.p+1) o.length=o := by
    rw [cut_join o (by omega) (by omega),cut_join o (by omega) (by omega),
      cut_join o (by omega) (by omega),cut_all]
  have atA : At o S.p (tag _ D.A) := S.atIdx J.first
  have atT : At o (k+1) (tag _ (D.tailW 2 false)) := by have := S.atIdx tb;rwa [t'] at this
  have nd : o.Nodup := S.nd
  have s2m : ∀ w, Big w → Per w ((h+1)*(2+1)) → Nonzero w →
      (tag _ w∈DD.Blocks.cut o (k+1) (S.p+1) ↔ D.A ≼ w ∧ w ≼ D.tailW 2 false) := by
    intro w bw pw nz
    constructor
    · intro m
      obtain ⟨v,v1,v2,V⟩ := in_cut m
      exact ⟨leAt O pw J.first.2.2.2 (bw.head nz) J.first.head V atA (by omega),
        leAt O tb.2.2.2 pw tb.head (bw.head nz) atT V v1⟩
    rintro ⟨lo,hi⟩
    have m : tag _ w∈o := by
      apply (O.1 _).mpr
      rw [tagStream hn pw]
      exact bw.bottom (k:=(h+1)*(2+1)-1) (by rwa [Nat.sub_add_cancel (by omega)]) nz
    obtain ⟨v,V⟩ := List.mem_iff_getElem.mp m
    have v1 : k+1≤v := by
      apply Nat.le_of_not_lt;intro e
      have g := leAt O pw tb.2.2.2 (bw.head nz) tb.head V atT (Nat.le_of_lt e)
      have q := hi.antisym g
      subst q
      have := (show At o v _ from V).posEq atT nd
      omega
    have v2 : v≤S.p := by
      apply Nat.le_of_not_lt;intro e
      have g := leAt O J.first.2.2.2 pw J.first.head (bw.head nz) atA V (Nat.le_of_lt e)
      have q := lo.antisym g
      have V' : At o v (tag _ D.A) := by rw [q];exact V
      have := V'.posEq atA nd
      omega
    have V' : At o v (tag _ w) := V
    rw [←cut_join o v1 (show v≤S.p+1 by omega),←cut_join o (show v≤v+1 by omega) (show v+1≤S.p+1 by omega),
      V'.one]
    simp
  have q0 : ∀ K∈q, K.before≠J.before := fun K k e =>
    (List.pairwise_cons.mp u).1 K k e.symm
  have ext : ∀ {w}, Clear J w → Ext _ q w := fun {w} g => ⟨g.1,g.2.1,g.2.2.1,fun K k => g.2.2.2 K (q0 K k)⟩
  have notmov : ∀ w, D.tailW 2 true ≺ w → ¬(D.A ≼ w ∧ w ≼ D.tailW 2 false) := by
    intro w g ⟨_,e⟩
    exact e ((D.tCut (by omega)).lt.tr g)
  let F : Frame ((h+1)*(2+1)) := {
    q0 := q
    mov := fun w => D.A ≼ w ∧ w ≼ D.tailW 2 false
    lo := D.seg 3 2 false
    hi := D.seg 3 1 false
    cut := D.firstCut (by omega) (by omega)
    loX := ext cu
    hiX := ext cv
    loM := notmov _ (D.auxAhead (by omega) _)
    hiM := notmov _ (D.auxAhead (by omega) _) }
  have silent2 : ∀ p : W → Prop, (∀ w, p w → Kept F q w) →
      (DD.Blocks.cut o (k+1) (S.p+1)).filter (mark ((h+1)*(2+1)) p)=[] := by
    intro pr sub
    apply List.filter_eq_nil_iff.mpr
    intro v m onv
    obtain ⟨w,g,rfl⟩ := marked.mp onv
    have kw := sub w g
    have dat := kw.full.data
    have bw : Big w := by
      rcases kw with ⟨K,_,e⟩|e
      · exact e.2.2.1
      exact e.1.1
    have mv := (s2m w bw dat.1 ⟨0,dat.2⟩).mp m
    rcases kw with e|e
    · have zn : J.D.Zone J.m w :=
        .terminal ((J.jump.lt.le).tr mv.1) (mv.2.tr (D.tCut (by omega)).lt.le)
      have := clearZone s u zn dat.1
      rw [retained.mpr ⟨w,Or.inl e,rfl⟩] at this
      contradiction
    exact e.2 mv
  have pend : ∀ pr : W → Prop, (∀ w, pr w → Kept F q w) → (∀ w, pr w → ¬Marked J w) →
      Preserves (mark ((h+1)*(2+1)) pr) o (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
      DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length) := by
    intro pr sub no
    have cl := silent2 pr sub
    have offP : ∀ {w}, Marked J w → mark ((h+1)*(2+1)) pr (tag _ w)=false := by
      intro w g
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨v,m,e⟩ := marked.mp e
      have := tagInj hn (sub v m).full.data.1 g.2.2.2 e
      subst this
      exact no v m g
    refine ⟨?_,?_⟩
    · conv => lhs;rw [←whole]
      simp [List.filter_reverse,cl]
    intro x y X Y L
    rw [←whole,List.append_assoc,List.append_assoc] at L
    rcases linkSplit L start (offP z.1) X with t|t
    · exact (((t.left _).left _).left _)
    rcases linkSplit t mid (offP ta) X with g|g
    · exact (g.right _).left _
    rcases linkSplit g part (offP J.first) X with k|k
    · exact False.elim (silentPart cl k X)
    exact k.right _
  have ord : o.filter (mark _ (Kept F q))=(DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
      DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length).filter (mark _ (Kept F q)) := by
    have cl := silent2 (Kept F q) (fun _ g => g)
    conv => lhs;rw [←whole]
    simp [List.filter_reverse,cl]
  have pendQ := pend (Pend q) (fun _ => Or.inl) (fun w ⟨K,k,m⟩ g => by
    have := clearZone s u g.2.1 m.2.2.2
    rw [retained.mpr ⟨w,Or.inl ⟨K,k,m⟩,rfl⟩] at this
    contradiction)
  have pendS := pend (Safe _) (fun w g => Or.inr ⟨ext (Clear.ofSafe g),fun mv => g.2.2.2 J
      (.terminal ((J.jump.lt.le).tr mv.1) (mv.2.tr (D.tCut (by omega)).lt.le))⟩)
    (fun w g m => g.2.2.2 J m.2.1)
  have T : Three D hn (DD.Blocks.cut o 0 (i+1)) (DD.Blocks.cut o (i+1) (k+1))
      (DD.Blocks.cut o (k+1) (S.p+1)) (DD.Blocks.cut o (S.p+1) o.length) :=
    ⟨by rw [whole];exact O,routeLast start,mid.cons,routeLast mid,part.cons,routeLast part,fin.cons,s2m⟩
  have mids : ∀ e, Ext _ F.q0 e → F.mov e →
      [tag _ F.lo,tag _ e].Sublist (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
        DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length) ∧
      [tag _ e,tag _ F.hi].Sublist (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
        DD.Blocks.cut o (i+1) (k+1)++DD.Blocks.cut o (S.p+1) o.length) := by
    intro e E M
    have m := (s2m e E.1 E.2.1 E.2.2.1).mpr M
    obtain ⟨g1,e1⟩ := T.preEnd
    obtain ⟨g2,e2⟩ := T.s1Start
    have m1 : tag _ (D.seg 3 2 false)∈DD.Blocks.cut o 0 (i+1) := by rw [e1];simp
    have m2 : tag _ (D.seg 3 1 false)∈DD.Blocks.cut o (i+1) (k+1) := by rw [e2];simp
    have a1 := (List.singleton_sublist.mpr m1).append (List.singleton_sublist.mpr (List.mem_reverse.mpr m))
    have a2 := (List.singleton_sublist.mpr (List.mem_reverse.mpr m)).append (List.singleton_sublist.mpr m2)
    constructor
    · rw [List.append_assoc]
      exact a1.trans (List.sublist_append_left _ _)
    rw [List.append_assoc,List.append_assoc,←List.append_assoc (DD.Blocks.cut o (k+1) (S.p+1)).reverse]
    exact (a2.trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
  obtain ⟨t,P,Z,I⟩ := finish (F:=F) O (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2
    (fun _ k => k) (by rw [whole] at p;exact p) pendQ ord mids r
  rw [whole] at p
  have pm := (P.trans p).map (rep hn)
  refine ⟨_,_,_,_,t,_,_,T,⟨pm.nodup_iff.mpr Sp.1,fun z m => Sp.2.1 z ((P.trans p).mem_iff.mp m),
    fun z v => pm.mem_iff.mpr (Sp.2.2 z v)⟩,Z,by rw [whole];exact P.trans p,
    I.restrict (fun _ => mark_mono fun _ => ext),?_⟩
  rw [whole]
  exact pendS.chain (I.restrict (fun _ => mark_mono fun _ g => ext (Clear.ofSafe g)))
end DD.Steps.Repair
#print axioms DD.Steps.Repair.traceThree

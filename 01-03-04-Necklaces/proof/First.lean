import Tracked
/-! The repair of a root of length n/3, performed FIRST and written out as an explicit list, followed by
all other repairs. The conclusion is about one path. -/
namespace DD.Blocks.Repair
open DD DD.Blocks
variable {n : Nat} {hn : 0<n} {x y w : W} {J K : Job n} {q : List (Job n)}

/-- canonical and outside every repair zone except possibly those of `J` -/
def Clear (J : Job n) (w : W) : Prop :=
  Big w ∧ Per w n ∧ Nonzero w ∧ ∀ K : Job n, K.before≠J.before → ¬K.D.Zone K.m w

theorem Clear.ofSafe (h : Safe n w) : Clear J w := ⟨h.1,h.2.1,h.2.2.1,fun K _ => h.2.2.2 K⟩

theorem rankAt {l : List (Word n)} (O : Ordered hn l) {i j : Nat} {u v : Word n}
    (a : At l i u) (b : At l j v) (ij : i<j) : rank hn u<rank hn v := by
  have := List.pairwise_iff_getElem.mp O.2 i j a.lt b.lt ij
  rwa [a.choose_spec,b.choose_spec] at this

theorem leAt {l : List (Word n)} (O : Ordered hn l) {i j : Nat} (px : Per x n) (py : Per y n)
    (x0 : x 0=true) (y0 : y 0=true) (a : At l i (tag n x)) (b : At l j (tag n y)) (ij : i≤j) : y ≼ x := by
  intro e
  have t := tagRank hn py px y0 x0 e
  rcases Nat.lt_or_eq_of_le ij with h|h
  · have := rankAt O a b h;omega
  subst h
  rw [a.uniq b] at t;omega

/-- a queue in which the job `J` of largest root length comes first -/
theorem queueFrom {l : List (Word n)} (O : Ordered hn l) (J : Job n) (top : J.m=2) :
    ∃ q, Sorted (J::q) ∧ Unique (J::q) ∧ Covers (J::q) := by
  classical
  obtain ⟨q,u,s,c⟩ := queue O
  refine ⟨q.filter (fun K => decide (K.before≠J.before)),?_,?_,?_⟩
  · refine List.pairwise_cons.mpr ⟨fun K _ => ?_,s.filter _⟩
    have a := J.len
    have b := K.len
    have e := Nat.mul_le_mul_left (K.h+1) (show 3≤K.m+1 by have := K.size;omega)
    rw [top] at a
    omega
  · refine List.pairwise_cons.mpr ⟨fun K k => ?_,u.filter _⟩
    exact Ne.symm (by simpa using (List.mem_filter.mp k).2)
  intro I
  by_cases e : I.before=J.before
  · exact ⟨J,by simp,e⟩
  obtain ⟨K,k,g⟩ := c I
  exact ⟨K,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨k,by simpa [←g] using e⟩),g⟩

/-- The unrepaired list, cut at the three jumps of a three-block root. -/
structure Three (D : Data h) (hn : 0<(h+1)*(2+1)) (pre s1 s2 post : List (Word ((h+1)*(2+1)))) : Prop where
  ord : Ordered hn (pre++s1++s2++post)
  preEnd : ∃ l, pre=l++[tag _ (D.seg 3 2 false)]
  s1Start : ∃ l, s1=tag _ (D.seg 3 1 false)::l
  s1End : ∃ l, s1=l++[tag _ (D.tailW 2 true)]
  s2Start : ∃ l, s2=tag _ (D.tailW 2 false)::l
  s2End : ∃ l, s2=l++[tag _ D.A]
  postStart : ∃ l, post=tag _ (flip D.A (h+1) h)::l
  /-- s2 is exactly the interval from `A³` to `ABA` -/
  s2Mem : ∀ w, Big w → Per w ((h+1)*(2+1)) → Nonzero w →
    (tag _ w∈s2 ↔ D.A ≼ w ∧ w ≼ D.tailW 2 false)

theorem routeLast {α : Type} {E : α → α → Prop} {a b : α} {l : List α} (r : Route E a l b) :
    ∃ t, l=t++[b] := by
  induction r with
  | one => exact ⟨[],rfl⟩
  | join _ _ _ _ ih => obtain ⟨v,rfl⟩ := ih;exact ⟨_,by rw [←List.append_assoc]⟩

set_option maxHeartbeats 1600000 in
/-- **Joint repair trace** at a root of length n/3. One list `t` is a genuine path through all classes and
keeps, relative to the explicit once-repaired list, the order and every adjacency of all words outside
the zones of the other jobs. -/
theorem traceThree {h : Nat} (D : Data h) (hn : 0<(h+1)*(2+1)) (odd : ((h+1)*(2+1))%2=1)
    (cu : Clear (Job.mk h 2 D (by omega) (by omega) rfl) (D.seg 3 2 false))
    (cv : Clear (Job.mk h 2 D (by omega) (by omega) rfl) (D.seg 3 1 false)) :
    ∃ pre s1 s2 post t a b, Three D hn pre s1 s2 post ∧ Spans hn 0 t ∧
      Route (OrbAdj hn) a t b ∧ t.Perm (pre++s1++s2++post) ∧
      Preserves (mark ((h+1)*(2+1)) (Clear (Job.mk h 2 D (by omega) (by omega) rfl))) (pre++s2.reverse++s1++post) t ∧
      Preserves (mark ((h+1)*(2+1)) (Safe ((h+1)*(2+1)))) (pre++s1++s2++post) t := by
  let J : Job ((h+1)*(2+1)) := Job.mk h 2 D (by omega) (by omega) rfl
  obtain ⟨o,a,b,O,Sp,R⟩ := jobRoute hn odd
  obtain ⟨q,s,u,c⟩ := queueFrom O J rfl
  rw [covered hn c] at R
  let S : DD.Blocks.Live J := ⟨q,a,b,o,o,s,u,O,.refl _,⟨rfl,fun _ _ _ _ g => g⟩,R⟩
  have z : Marked J (D.seg 3 2 false) ∧ Marked J (D.seg 3 1 false) := DD.Blocks.Live.zeroMarks
  have ta : Marked J (D.tailW 2 true) := DD.Blocks.Live.termMark _
  have tb : Marked J (D.tailW 2 false) := DD.Blocks.Live.termMark _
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
  have l1 := S.link z.1 J.first (D.openLink (by omega))
  have l2 := S.sym (S.link z.2 tb D.shortLink)
  have l3 := S.link ta J.last (D.closeLink (by omega))
  obtain ⟨r,p⟩ := repairThree (symmetry hn q) start mid part fin l1 l2 l3
  generalize ei : S.idx (D.seg 3 2 false)=i at *
  generalize ek : S.idx (D.tailW 2 true)=k at *
  have ll : S.l=o := rfl
  rw [ll] at start mid part fin r p
  have t' : S.idx (D.tailW 2 false)=k+1 := t
  rw [c0] at mid r p
  rw [t'] at part r p
  change Route (Allow hn q) S.a (DD.Blocks.cut o 0 (i+1)++(DD.Blocks.cut o (k+1) (S.p+1)).reverse++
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
end DD.Blocks.Repair
#print axioms DD.Blocks.Repair.traceThree

import Dispatch
/-! P2: exact block structure of the repair zones of `DD.Blocks.Data.Zone`, and nonmembership tests
feeding `DD.Blocks.Safe`.  `d=h+1` is the root length, `k=m+1` the exponent, `n=d*k`.
Words `w : W` are the CANONICAL (rotated, `Big`) streams, index 0 being the first letter. The listed
`tag n w` is `takeBits n (R w 1)`; no statement below is about the letters of the tag. -/
namespace Opus01
open DD DD.Blocks
variable {h m n i j k : Nat} {w x y : W}

/-- the partner of the root: last letter of the block changed -/
abbrev mate (D : Data h) : W := flip D.A (h+1) h

/-! ### elementary order facts -/
theorem valEq (p : Per x n) (q : Per y n) (hn : 0<n) (e : value x n=value y n) : x=y :=
  (sameVal e).all p q hn

theorem leOfVal (e : value x n < value y n) : x ≼ y := (DD.Blocks.Data.transfer e).le

theorem matePer (D : Data h) : Per (mate D) (h+1) := loopPer _ _

theorem mateParity (D : Data h) : P (mate D) (h+1)=false := by
  have p := altPar (x:=D.A) (h:=h) true
  rw [D.ao] at p;exact p

theorem mateLt (D : Data h) : value (mate D) (h+1) < value D.A (h+1) := by
  have := D.vb;unfold mate;omega

theorem altVal (D : Data h) (b : Bool) : value (mate D) (h+1) ≤ value (alt h D.A b) (h+1) := by
  cases b
  · exact Nat.le_of_lt (mateLt D)
  exact Nat.le_refl _

/-- larger first block gives larger value on every longer range -/
theorem valGrow {d r : Nat} (a : value x d < value y d) (l : d≤r) : value x r < value y r := by
  apply Nat.lt_of_not_ge
  intro g
  have := truncVal g l
  omega

/-- A stream made of `r` blocks, each `A` or its partner, is at least `B^r` in forward rank. -/
theorem mateLow (D : Data h) (r : Nat) : ∀ x : W,
    (∀ j, j<r → ∃ b, EqP (R x ((h+1)*j)) (alt h D.A b) (h+1)) →
    value (mate D) ((h+1)*r) ≤ value x ((h+1)*r) := by
  induction r with
  | zero => intro x _;simp [value]
  | succ r ih =>
    intro x f
    obtain ⟨b,e⟩ := f 0 (by omega)
    rw [Nat.mul_zero,r0] at e
    have E : (h+1)*(r+1)=(h+1)+(h+1)*r := by rw [Nat.mul_succ,Nat.add_comm]
    cases b
    · apply Nat.le_of_lt
      apply valGrow (d:=h+1) _ (by omega)
      rw [e.value_eq];exact mateLt D
    have e' : EqP (mate D) x (h+1) := e.sym
    rw [E,valueSplit e']
    rw [show P (mate D) (h+1)=false from mateParity D,show R (mate D) (h+1)=mate D from matePer D]
    simp only [Bool.false_eq_true,if_false]
    apply ih
    intro j l
    obtain ⟨c,g⟩ := f (j+1) (by omega)
    refine ⟨c,?_⟩
    rwa [rr,show h+1+(h+1)*j=(h+1)*(j+1) by rw [Nat.mul_succ,Nat.add_comm]]

/-! ### membership of the named endpoints -/
theorem rootMember (D : Data h) (size : 2≤m) : D.Zone m D.A :=
  .terminal (D.tert m).lt.le ((D.tAhead size).tr (D.tCut size).lt).le

theorem mateMember (D : Data h) (size : 2≤m) : D.Zone m (mate D) :=
  .terminal (irr _) (((D.tert m).lt.tr (D.tAhead size)).tr (D.tCut size).lt).le

/-! ### terminal zone, exact -/
def TerminalBlocks (D : Data h) (m : Nat) (w : W) : Prop :=
  ∀ j, j≤m → ∃ b, EqP (R w ((h+1)*j)) (alt h D.A b) (h+1)

theorem terminal_iff (D : Data h) (size : 2≤m) (bw : Big w) (pw : Per w ((h+1)*(m+1))) :
    (mate D ≼ w ∧ w ≼ D.tailW m true) ↔ TerminalBlocks D m w := by
  constructor
  · rintro ⟨lo,hi⟩ j l
    have t := terminalSupport (D.tert m) D.prim.2.1 (loopPer _ _) (flipP _ (by omega)) D.ao
      (mateParity D) (by omega) (D.tfirst m true) (D.tailRest m) bw pw lo hi j (by omega)
    rcases t with f|f
    · exact ⟨false,f⟩
    exact ⟨true,f⟩
  intro f
  have pos : 0<(h+1)*(m+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨b,e⟩ := f 0 (by omega)
  rw [Nat.mul_zero,r0] at e
  cases b with
  | true =>
    -- first block B: then every block is B
    have low := mateLow D (m+1) w (fun j l => f j (by omega))
    have eq : w=mate D := by
      apply valEq pw ((matePer D).extend (Nat.dvd_mul_right _ _)) pos
      apply Nat.le_antisymm _ low
      apply (Nat.le_of_eq _ : value w _ ≤ value (mate D) _)
      apply EqP.value_eq
      intro i l
      have dl : i/(h+1)<m+1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm])
      obtain ⟨c,g⟩ := f (i/(h+1)) (by omega)
      have c1 : c=true := by
        cases c with
        | true => rfl
        | false =>
          have a := maxVal bw ((h+1)*(i/(h+1))) (h+1)
          rw [g.value_eq,e.value_eq] at a
          exact absurd (mateLt D) (Nat.not_lt_of_ge a)
      subst c
      have u := g (i%(h+1)) (Nat.mod_lt _ (Nat.succ_pos _))
      rw [R,Nat.add_comm,Nat.mod_add_div] at u
      rw [u];exact (matePer D).bit i
    rw [eq]
    exact ⟨irr _,(((D.tert m).lt.tr (D.tAhead size)).tr (D.tCut size).lt).le⟩
  | false =>
    refine ⟨leOfVal (n:=h+1) (by rw [e.value_eq];exact mateLt D),?_⟩
    have pt : Per (D.tailW m true) ((h+1)*(m+1)) := by unfold Data.tailW Data.term;exact periodic _
    have first : EqP (D.tailW m true) w (h+1) := (D.tfirst m true).tr e.sym
    have low := mateLow D m (R w (h+1)) (by
      intro j l
      obtain ⟨c,g⟩ := f (j+1) (by omega)
      refine ⟨c,?_⟩
      rwa [rr,show h+1+(h+1)*j=(h+1)*(j+1) by rw [Nat.mul_succ,Nat.add_comm]])
    have rest := (D.tailRest m).value_eq
    rcases Nat.eq_or_lt_of_le low with q|q
    · have z := (D.tailRest m).tr (sameVal q)
      have : D.tailW m true=w := by
        apply EqP.all _ pt pw pos
        intro i l
        by_cases a : i<h+1
        · exact first i a
        have E : (h+1)*(m+1)=(h+1)*m+(h+1) := Nat.mul_succ _ _
        have u := z (i-(h+1)) (by omega)
        simpa only [R,Nat.add_sub_of_le (Nat.le_of_not_lt a)] using u
      rw [this];exact irr _
    exact (first.down ((D.tfirst m true).par.trans D.ao)
      (DD.Blocks.Data.transfer (n:=(h+1)*m) (by rw [rest];exact q))).le

/-! ### short auxiliary zone (k=3), exact: two words -/
theorem short_iff (D : Data h) (bw : Big w) (pw : Per w ((h+1)*(2+1))) :
    (D.seg 3 1 false ≼ w ∧ w ≼ D.seg 3 2 false) ↔ (w=D.seg 3 1 false ∨ w=D.seg 3 2 false) := by
  have c := D.firstCut (m:=2) (by omega) (by omega)
  constructor
  · rintro ⟨lo,hi⟩
    by_cases l : D.seg 3 1 false=w
    · exact Or.inl l.symm
    by_cases u : w=D.seg 3 2 false
    · exact Or.inr u
    exact False.elim (c.gap w pw bw (lo.strict l) (hi.strict u))
  rintro (e|e)
  · rw [e];exact ⟨irr _,c.lt.le⟩
  rw [e];exact ⟨c.lt.le,irr _⟩

/-- The two short words in block form: `G H' A` and `G H A`, `H'` being `H` with last letter changed. -/
def ShortBlocks (D : Data h) (w : W) : Prop :=
  EqP w D.G (h+1) ∧ (∃ b, EqP (R w ((h+1)*1)) (alt h D.H b) (h+1)) ∧ EqP (R w ((h+1)*2)) D.A (h+1)

theorem segShort (D : Data h) (pw : Per w ((h+1)*(2+1))) :
    (w=D.seg 3 1 false ∨ w=D.seg 3 2 false) ↔ ShortBlocks D w := by
  have q : ∀ b, ∃ t, Data.run 3 t false 1=b ∧ Data.run 3 t false 2=false ∧ (b=true → t=1) ∧ (b=false → t=2) := by
    intro b;cases b
    · exact ⟨2,by decide,by decide,by decide,by decide⟩
    exact ⟨1,by decide,by decide,by decide,by decide⟩
  constructor
  · intro e
    have g : ∃ t, w=D.seg 3 t false := by rcases e with e|e <;> exact ⟨_,e⟩
    obtain ⟨t,rfl⟩ := g
    refine ⟨D.init _ (by decide),⟨_,by simpa [Data.blk] using D.seq (Data.run 3 t false) (show 1<3 by omega)⟩,?_⟩
    have := D.seq (Data.run 3 t false) (show 2<3 by omega)
    simpa [Data.blk,Data.run,alt] using this
  rintro ⟨a,⟨b,e⟩,c⟩
  obtain ⟨t,t1,t2,u,v⟩ := q b
  have eq : w=D.seg 3 t false := by
    apply EqP.all _ pw (D.segPer 3 t false) (Nat.mul_pos (Nat.succ_pos h) (by omega))
    have A := D.init (Data.run 3 t false) (show 0<3 by omega)
    have B := D.seq (Data.run 3 t false) (show 1<3 by omega)
    have C := D.seq (Data.run 3 t false) (show 2<3 by omega)
    simp only [Data.blk,t1,t2,alt] at B C
    simp only [alt] at e
    intro i l
    by_cases p : i<h+1
    · exact (a i p).trans (A i p).symm
    by_cases r : i<(h+1)*2
    · have z := (e (i-(h+1)) (by omega)).trans (B (i-(h+1)) (by omega)).symm
      simpa only [R,Nat.mul_one,Nat.add_sub_of_le (Nat.le_of_not_lt p)] using z
    have z := (c (i-(h+1)*2) (by omega)).trans (C (i-(h+1)*2) (by omega)).symm
    simpa only [R,Nat.add_sub_of_le (Nat.le_of_not_lt r)] using z
  cases b
  · right;rw [eq,v rfl]
  left;rw [eq,u rfl]

/-! ### long auxiliary zone (k≥5), exact -/
/-- Three controlled blocks and a bound on the rest. The later blocks need not be `A` or `B`. -/
structure LongBlocks (D : Data h) (m : Nat) (w : W) : Prop where
  first : EqP w D.G (h+1)
  second : EqP (R w (h+1)) D.H (h+1)
  third : EqP (R w ((h+1)*2)) D.A h
  tail : value (mate D) ((h+1)*(m-2)) ≤ value (R w ((h+1)*3)) ((h+1)*(m-2))

theorem auxHead (D : Data h) (size : 4≤m) (s : W) (s1 : s 1=false) :
    EqP (D.aux (m+1) s) D.G (h+1) ∧ EqP (R (D.aux (m+1) s) (h+1)) D.H (h+1) ∧
    EqP (R (D.aux (m+1) s) ((h+1)*2)) (alt h D.A (s 2)) (h+1) ∧
    P (D.aux (m+1) s) ((h+1)*2)=true := by
  refine ⟨D.init _ (by omega),?_,?_,by rw [D.firstParity s (by omega),s1];rfl⟩
  · simpa [Data.blk,s1,alt] using D.seq s (show 1<m+1 by omega)
  simpa [Data.blk] using D.seq s (show 2<m+1 by omega)

theorem auxTail (D : Data h) (size : 4≤m) (s : W) :
    value (mate D) ((h+1)*(m-2)) ≤ value (R (D.aux (m+1) s) ((h+1)*3)) ((h+1)*(m-2)) := by
  apply mateLow
  intro j l
  have e := D.seq s (show 3+j<m+1 by omega)
  rw [Data.blk,if_neg (by omega),if_neg (by omega)] at e
  exact ⟨_,by rwa [rr,←Nat.mul_add]⟩

theorem two (a : EqP w x (h+1)) (b : EqP (R w (h+1)) (R x (h+1)) (h+1)) :
    EqP w x ((h+1)*2) := by
  intro i l
  by_cases p : i<h+1
  · exact a i p
  simpa only [R,Nat.add_sub_of_le (Nat.le_of_not_lt p)] using b (i-(h+1)) (by omega)

theorem joinP {a b : Nat} (e : EqP w x a) (f : EqP (R w a) (R x a) b) : EqP w x (a+b) := by
  intro i l
  by_cases p : i<a
  · exact e i p
  simpa only [R,Nat.add_sub_of_le (Nat.le_of_not_lt p)] using f (i-a) (by omega)

theorem lastBit (D : Data h) (e : EqP x D.A h) : ∃ b, EqP x (alt h D.A b) (h+1) := by
  by_cases g : x h=D.A h
  · exact ⟨false,e.ext g⟩
  refine ⟨true,(e.tr (altPre true)).ext ?_⟩
  rw [alt,if_pos rfl,flipAt _ (by omega)]
  revert g;cases x h <;> cases D.A h <;> decide

theorem altBlock (D : Data h) {a b : Bool}
    (e : value (alt h D.A a) (h+1) ≤ value (alt h D.A b) (h+1)) (hb : b=true) : a=true := by
  subst b
  cases a
  · exact absurd (mateLt D) (Nat.not_lt_of_ge e)
  rfl

theorem long_iff (D : Data h) (size : 4≤m) (pw : Per w ((h+1)*(m+1))) :
    (∃ s t : W, s 1=false ∧ t 1=false ∧ D.aux (m+1) s ≼ w ∧ w ≼ D.aux (m+1) t) ↔
      LongBlocks D m w := by
  have E3 : (h+1)*3=(h+1)*2+(h+1) := Nat.mul_succ _ _
  have En : (h+1)*(m+1)=(h+1)*3+(h+1)*(m-2) := by rw [←Nat.mul_add];congr 1;omega
  constructor
  · rintro ⟨s,t,s1,t1,lo,hi⟩
    obtain ⟨sa,sb,sc,sp⟩ := auxHead D size s s1
    obtain ⟨ta,tb,tc,tp⟩ := auxHead D size t t1
    have st : EqP (D.aux (m+1) s) (D.aux (m+1) t) ((h+1)*2+h) :=
      joinP (two (sa.tr ta.sym) (sb.tr tb.sym))
        (((sc.sub (by omega)).tr (altPre _).sym).tr ((altPre _).tr (tc.sub (by omega)).sym))
    have sw := interval lo hi st
    have s2 := sw.sub (show (h+1)*2≤(h+1)*2+h by omega)
    have tw := st.sym.tr sw
    have t2 := tw.sub (show (h+1)*2≤(h+1)*2+h by omega)
    have third : EqP (R w ((h+1)*2)) D.A h :=
      ((sw.tail (Nat.le_refl _)).sym.tr (sc.sub (by omega))).tr (altPre _).sym
    refine ⟨(s2.sub (by omega)).sym.tr sa,(s2.tail (by omega)).sym.tr sb,third,?_⟩
    obtain ⟨b,e⟩ := lastBit D third
    have L := s2.rev sp lo              -- R w 2d ≼ R s 2d
    have H := t2.sym.rev (t2.sym.par.trans tp) hi   -- R t 2d ≼ R w 2d
    have val : ∀ {u v : W}, u ≼ v → value u (h+1) ≤ value v (h+1) := by
      intro u v g
      by_cases q : u=v
      · rw [q];exact Nat.le_refl _
      exact aheadVal (g.strict q) _
    have vL := val L
    have vH := val H
    rw [e.value_eq,sc.value_eq] at vL
    rw [e.value_eq,tc.value_eq] at vH
    have fin : ∀ u : W, R (D.aux (m+1) u) ((h+1)*3) ≼ R w ((h+1)*3) →
        value (mate D) ((h+1)*(m-2)) ≤ value (R w ((h+1)*3)) ((h+1)*(m-2)) := by
      intro u g
      refine Nat.le_trans (auxTail D size u) ?_
      by_cases q : R (D.aux (m+1) u) ((h+1)*3)=R w ((h+1)*3)
      · rw [q];exact Nat.le_refl _
      exact aheadVal (g.strict q) _
    cases b with
    | false =>
      have z : s 2=false := by
        cases c : s 2 with
        | false => rfl
        | true => have := altBlock D vL c;contradiction
      rw [z] at sc
      apply fin s
      have q : EqP (D.aux (m+1) s) w ((h+1)*3) := by
        rw [E3];exact joinP s2 (sc.tr e.sym)
      apply q.cancel _ lo
      rw [E3,pa,sp,sc.par];change (true ^^ P D.A (h+1))=false;rw [D.ao];rfl
    | true =>
      have z : t 2=true := altBlock D vH rfl
      rw [z] at tc
      apply fin t
      have q : EqP w (D.aux (m+1) t) ((h+1)*3) := by
        rw [E3];exact joinP t2.sym (e.tr tc.sym)
      apply q.rev _ hi
      rw [q.par,E3,pa,tp,tc.par];change (true ^^ P (mate D) (h+1))=true;rw [mateParity D];rfl
  intro ⟨a,b,c,tl⟩
  let s : W := fun i => decide (3≤i)
  let t : W := fun i => decide (2≤i)
  refine ⟨s,t,by simp [s],by simp [t],?_⟩
  obtain ⟨sa,sb,sc,sp⟩ := auxHead D size s (by simp [s])
  obtain ⟨ta,tb,tc,tp⟩ := auxHead D size t (by simp [t])
  have s2 : EqP (D.aux (m+1) s) w ((h+1)*2) := two (sa.tr a.sym) (sb.tr b.sym)
  have t2 : EqP (D.aux (m+1) t) w ((h+1)*2) := two (ta.tr a.sym) (tb.tr b.sym)
  rw [show s 2=false by simp [s]] at sc
  rw [show t 2=true by simp [t]] at tc
  have rest : ∀ u : W, (∀ i, 3≤i → u i=true) →
      EqP (R (D.aux (m+1) u) ((h+1)*3)) (mate D) ((h+1)*(m-2)) := by
    intro u f i l
    have dl : i/(h+1)<m-2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm])
    have e := D.seq u (show 3+i/(h+1)<m+1 by omega)
    have big : 3 ≤ 3+i/(h+1) := Nat.le_add_right _ _
    rw [Data.blk,if_neg (show 3+i/(h+1)≠0 by intro z;rw [z] at big;omega),
      if_neg (show 3+i/(h+1)≠1 by intro z;rw [z] at big;omega),f _ big] at e
    have v := e (i%(h+1)) (Nat.mod_lt _ (Nat.succ_pos _))
    rw [R,Nat.mul_add,Nat.add_assoc,Nat.add_comm ((h+1)*(i/(h+1))),Nat.mod_add_div] at v
    exact v.trans ((matePer D).bit i)
  have sr := rest s (by intro i l;simp [s,l])
  have tr := rest t (by intro i l;simp [t];omega)
  have same : ∀ u : W, EqP (D.aux (m+1) u) w ((h+1)*3) →
      EqP (R (D.aux (m+1) u) ((h+1)*3)) (R w ((h+1)*3)) ((h+1)*(m-2)) → D.aux (m+1) u=w := by
    intro u p q
    apply EqP.all (n:=(h+1)*(m+1)) _ (periodic _) pw (Nat.mul_pos (by omega) (by omega))
    rw [En];exact joinP p q
  obtain ⟨b',e⟩ := lastBit D c
  cases b' with
  | false =>
    have q : EqP (D.aux (m+1) s) w ((h+1)*3) := by rw [E3];exact joinP s2 (sc.tr e.sym)
    constructor
    · rcases Nat.eq_or_lt_of_le tl with g|g
      · rw [same s q (sr.tr (sameVal g))];exact irr _
      apply LtG.le
      apply q.up
      · rw [E3,pa,sp,sc.par];change (true ^^ P D.A (h+1))=false;rw [D.ao];rfl
      apply DD.Blocks.Data.transfer (n:=(h+1)*(m-2));rw [sr.value_eq];exact g
    apply LtG.le
    apply t2.down tp
    apply DD.Blocks.Data.transfer (n:=h+1);rw [tc.value_eq,e.value_eq];exact mateLt D
  | true =>
    have q : EqP (D.aux (m+1) t) w ((h+1)*3) := by rw [E3];exact joinP t2 (tc.tr e.sym)
    constructor
    · apply LtG.le
      apply s2.sym.down (s2.sym.par.trans sp)
      apply DD.Blocks.Data.transfer (n:=h+1);rw [sc.value_eq,e.value_eq];exact mateLt D
    rcases Nat.eq_or_lt_of_le tl with g|g
    · rw [same t q (tr.tr (sameVal g))];exact irr _
    apply LtG.le
    apply q.down
    · rw [E3,pa,tp,tc.par];change (true ^^ P (mate D) (h+1))=true;rw [mateParity D];rfl
    apply DD.Blocks.Data.transfer (n:=(h+1)*(m-2));rw [tr.value_eq];exact g

/-- **Exact zone characterization.** -/
theorem zone_iff (D : Data h) (size : 2≤m) (even : m%2=0) (bw : Big w)
    (pw : Per w ((h+1)*(m+1))) :
    D.Zone m w ↔ TerminalBlocks D m w ∨ (m=2 ∧ ShortBlocks D w) ∨ (4≤m ∧ LongBlocks D m w) := by
  constructor
  · intro z
    cases z with
    | terminal lo hi => exact Or.inl ((terminal_iff D size bw pw).mp ⟨lo,hi⟩)
    | short e lo hi =>
      subst e
      exact Or.inr (Or.inl ⟨rfl,(segShort D pw).mp ((short_iff D bw pw).mp ⟨lo,hi⟩)⟩)
    | long e s t a b lo hi =>
      exact Or.inr (Or.inr ⟨e,(long_iff D e pw).mp ⟨s,t,a,b,lo,hi⟩⟩)
  rintro (t|⟨e,s⟩|⟨e,l⟩)
  · obtain ⟨lo,hi⟩ := (terminal_iff D size bw pw).mpr t
    exact .terminal lo hi
  · subst e
    obtain ⟨lo,hi⟩ := (short_iff D bw pw).mpr ((segShort D pw).mpr s)
    exact .short rfl lo hi
  obtain ⟨s,t,a,b,lo,hi⟩ := (long_iff D e pw).mpr l
  exact .long e s t a b lo hi

/-! ## Letter tests -/
/-- a 1 followed by a 0: the start of a cyclic zero run -/
def Ten (w : W) (i : Nat) : Prop := w i=true ∧ w (i+1)=false

theorem zeroOne (b : Big w) (w0 : w 0=true) (z : ∃ i, w i=false) : w 1=false := by
  apply Classical.byContradiction
  intro ne
  have w1 : w 1=true := by revert ne;cases w 1 <;> decide
  have all : ∀ i, w i=true := by
    intro i
    induction i with
    | zero => exact w0
    | succ i ih =>
      apply Classical.byContradiction
      intro q
      have q0 : w (i+1)=false := by revert q;cases w (i+1) <;> decide
      apply b i
      refine ⟨1,?_,?_,?_⟩
      · intro j l
        rw [show j=0 by omega,w0,R,Nat.add_zero,ih]
      · rw [w1,R,q0];decide
      simp [P,w0,w1]
  obtain ⟨i,e⟩ := z
  rw [all i] at e;contradiction

theorem rootOne (D : Data h) : D.A 1=false := by
  apply zeroOne D.big D.headA
  apply Classical.byContradiction
  intro q
  have all : ∀ i, D.A i=true := fun i => by
    cases c : D.A i with
    | true => rfl
    | false => exact absurd ⟨i,c⟩ q
  have := D.prim.2.2 1 (by omega) (by funext i;simp [R,all])
  have := D.long;omega

theorem tenAlt (D : Data h) (b : Bool) : Ten (alt h D.A b) 0 := by
  refine ⟨D.headAlt b,?_⟩
  rw [←altPre b 1 (by have := D.long;omega)];exact rootOne D

theorem Ten.move {d : Nat} (e : EqP (R w j) x d) (t : Ten x 0) (l : 2≤d) : Ten w j := by
  have a := e 0 (by omega)
  have b := e 1 (by omega)
  exact ⟨a.trans t.1,b.trans t.2⟩

theorem specialA (D : Data h) (top : ∀ i, 0<i → i≤h+1 → P D.A i=true) :
    ∀ i, 0<i → i<h+1 → D.A i=false := by
  intro i a b
  have q := top (i+1) (by omega) (by omega)
  rw [P,top i a (by omega)] at q
  revert q;cases D.A i <;> decide

theorem tenG (D : Data h) : Ten D.G 0 := by
  rcases D.kind with ⟨a,_,e,_⟩|⟨a,_,_⟩
  · have g0 : D.G 0=true := lead1 D.headA a.lt.le
    refine ⟨g0,zeroOne a.bx g0 ?_⟩
    apply Classical.byContradiction
    intro q
    have all : ∀ i, D.G i=true := fun i => by
      cases c : D.G i with
      | true => rfl
      | false => exact absurd ⟨i,c⟩ q
    have p : Per D.G 1 := by funext i;simp [R,all]
    have := oddRepeat p (h/2)
    have o := D.odd
    rw [show 1*(2*(h/2)+1)=h+1 by omega,e] at this
    simp [P,all] at this
  rw [a];exact tenAlt D false

/-- A block at least the partner block in rank starts with 10. -/
theorem tenOfVal (D : Data h) {r : Nat} (l : 2≤r) (e : value (mate D) r ≤ value x r) : Ten x 0 := by
  have q := truncVal e l
  obtain ⟨a,b⟩ := tenAlt D true
  change mate D 0=true at a
  change mate D 1=false at b
  simp only [value,P,a,b] at q
  unfold Ten
  revert q
  simp only [Nat.zero_add]
  cases x 0 <;> cases x 1 <;> simp

/-- Regular test for period `d`, exponent `k`: the second and third aligned blocks begin with 10 and agree
in their first `d-1` letters; for `k≥5` the fourth block also begins with 10. The first block either agrees
with the second in its first `d-1` letters (terminal zone) or has even weight (regular auxiliary zone). -/
structure Reg (w : W) (d k : Nat) : Prop where
  second : Ten w d
  third : Ten w (d+d)
  echo : EqP (R w d) (R w (d+d)) (d-1)
  front : EqP w (R w d) (d-1) ∨ P w d=false
  fourth : 5≤k → Ten w (d+d+d)

/-- Special auxiliary test: `1 0^{d-1} | 1 0^{d-3} 1 x | 1 0^{d-2} y`. -/
structure Spec (w : W) (d k : Nat) : Prop where
  head : w 0=true
  zeros : ∀ i, 0<i → i<d → w i=false
  b2 : w d=true
  z2 : ∀ i, 0<i → i+2<d → w (d+i)=false
  e2 : w (d+(d-2))=true
  b3 : w (d+d)=true
  z3 : ∀ i, 0<i → i+1<d → w (d+d+i)=false
  last2 : 5≤k → w (d+(d-1))=false
  last3 : k=3 → w (d+d+(d-1))=false
  fourth : 5≤k → Ten w (d+d+d)

def Regular (D : Data h) : Prop := D.H=D.A ∧ P D.G (h+1)=false
def Special (D : Data h) : Prop :=
  D.G=D.A ∧ (∀ i, 0<i → i≤h+1 → P D.A i=true) ∧ D.H=flip D.A (h+1) (h-1)

theorem kinds (D : Data h) : Regular D ∨ Special D := by
  rcases D.kind with ⟨_,_,p,e⟩|a
  · exact Or.inl ⟨e,p⟩
  exact Or.inr a

theorem terminalReg (D : Data h) (size : 2≤m) (t : TerminalBlocks D m w) :
    Reg w (h+1) (m+1) := by
  have hl := D.long
  obtain ⟨a,o⟩ := t 0 (by omega)
  rw [Nat.mul_zero,r0] at o
  obtain ⟨b,p⟩ := t 1 (by omega)
  obtain ⟨c,q⟩ := t 2 (by omega)
  rw [Nat.mul_one] at p
  rw [Nat.mul_two] at q
  refine ⟨Ten.move p (tenAlt D b) (by omega),Ten.move q (tenAlt D c) (by omega),?_,?_,?_⟩
  · exact ((p.sub (by omega)).tr (altPre _).sym).tr ((altPre _).tr (q.sub (by omega)).sym)
  · exact Or.inl (((o.sub (by omega)).tr (altPre _).sym).tr ((altPre _).tr (p.sub (by omega)).sym))
  intro s
  obtain ⟨b,r⟩ := t 3 (by omega)
  have := Ten.move r (tenAlt D b) (by omega)
  rwa [Nat.mul_succ,Nat.mul_two] at this

theorem longFourth (D : Data h) (size : 4≤m) (l : LongBlocks D m w) :
    Ten w (h+1+(h+1)+(h+1)) := by
  have hl := D.long
  have := Nat.mul_le_mul_left (h+1) (show 2≤m-2 by omega)
  have t := tenOfVal D (by omega) l.tail
  rwa [Ten,R,R,Nat.mul_succ,Nat.mul_two] at t

theorem auxReg (D : Data h) (r : Regular D)
    (a : (m=2 ∧ ShortBlocks D w) ∨ (4≤m ∧ LongBlocks D m w)) : Reg w (h+1) (m+1) := by
  have hl := D.long
  have fr : P w (h+1)=false := by
    rcases a with ⟨_,p,_⟩|⟨_,l⟩
    · rw [p.par];exact r.2
    rw [l.first.par];exact r.2
  have go : ∀ b, EqP (R w (h+1)) (alt h D.A b) (h+1) → EqP (R w (h+1+(h+1))) D.A h →
      (5≤m+1 → Ten w (h+1+(h+1)+(h+1))) → Reg w (h+1) (m+1) := by
    intro b p q f
    refine ⟨Ten.move p (tenAlt D b) (by omega),Ten.move q (tenAlt D false) (by omega),?_,Or.inr fr,f⟩
    exact ((p.sub (by omega)).tr (altPre _).sym).tr q.sym
  rcases a with ⟨e,_,⟨b,p⟩,q⟩|⟨e,l⟩
  · rw [Nat.mul_one,r.1] at p
    rw [Nat.mul_two] at q
    exact go b p (q.sub (by omega)) (by omega)
  have p := l.second
  have q := l.third
  rw [r.1] at p
  rw [Nat.mul_two] at q
  exact go false p q (fun _ => longFourth D e l)

theorem auxSpec (D : Data h) (s : Special D)
    (a : (m=2 ∧ ShortBlocks D w) ∨ (4≤m ∧ LongBlocks D m w)) : Spec w (h+1) (m+1) := by
  have hl := D.long
  obtain ⟨g,top,H⟩ := s
  have za := specialA D top
  have a0 := D.headA
  have H0 : D.H 0=true := by rw [H,flipEq _ (by omega) (by omega)];exact a0
  have Hz : ∀ i, 0<i → i+2<h+1 → D.H i=false := by
    intro i u v;rw [H,flipEq _ (by omega) (by omega)];exact za i u (by omega)
  have He : D.H (h-1)=true := by rw [H,flipAt _ (by omega),za _ (by omega) (by omega)];rfl
  have Hl : D.H h=false := by rw [H,flipEq _ (by omega) (by omega)];exact za _ (by omega) (by omega)
  have go : EqP w D.G (h+1) → EqP (R w (h+1)) D.H h → EqP (R w (h+1+(h+1))) D.A h →
      (5≤m+1 → w (h+1+(h+1-1))=false) → (m+1=3 → w (h+1+(h+1)+(h+1-1))=false) →
      (5≤m+1 → Ten w (h+1+(h+1)+(h+1))) → Spec w (h+1) (m+1) := by
    intro p q r u v f
    rw [g] at p
    refine ⟨(p 0 (by omega)).trans a0,fun i a b => (p i b).trans (za i a b),
      (q 0 (by omega)).trans H0,fun i a b => (q i (by omega)).trans (Hz i a b),?_,
      (r 0 (by omega)).trans a0,fun i a b => (r i (by omega)).trans (za i a (by omega)),u,v,f⟩
    have := (q (h-1) (by omega)).trans He
    rwa [R] at this
  rcases a with ⟨e,p,⟨b,q⟩,r⟩|⟨e,l⟩
  · rw [Nat.mul_one] at q
    rw [Nat.mul_two] at r
    refine go p ((q.sub (by omega)).tr (altPre _).sym) (r.sub (by omega)) (by omega) ?_ (by omega)
    intro _;exact (r h (by omega)).trans (za h (by omega) (by omega))
  have r := l.third
  rw [Nat.mul_two] at r
  exact go l.first (l.second.sub (by omega)) r
    (fun _ => (l.second h (by omega)).trans Hl) (by omega) (fun _ => longFourth D e l)

theorem zone_ten (D : Data h) (size : 2≤m) (even : m%2=0) (bw : Big w)
    (pw : Per w ((h+1)*(m+1))) (z : D.Zone m w) : Ten w 0 := by
  have hl := D.long
  rcases (zone_iff D size even bw pw).mp z with t|⟨_,p,_⟩|⟨_,l⟩
  · obtain ⟨b,p⟩ := t 0 (by omega)
    exact Ten.move p (tenAlt D b) (by omega)
  · exact Ten.move (j:=0) (by rwa [r0]) (tenG D) (show 2≤h+1 by omega)
  exact Ten.move (j:=0) (by rw [r0];exact l.first) (tenG D) (show 2≤h+1 by omega)

/-- **Fine necessary test (all d).** -/
theorem zone_fine (D : Data h) (size : 2≤m) (even : m%2=0) (bw : Big w)
    (pw : Per w ((h+1)*(m+1))) (z : D.Zone m w) :
    Reg w (h+1) (m+1) ∨ Spec w (h+1) (m+1) := by
  rcases (zone_iff D size even bw pw).mp z with t|a
  · exact Or.inl (terminalReg D size t)
  rcases kinds D with r|s
  · exact Or.inl (auxReg D r a)
  exact Or.inr (auxSpec D s a)

/-! ### d = 3 -/
theorem threeRoot (D : Data 2) : D.A 0=true ∧ D.A 1=false ∧ D.A 2=false := by
  have a := D.headA
  have b := rootOne D
  have o := D.ao
  refine ⟨a,b,?_⟩
  simp only [P,a,b] at o
  revert o;cases D.A 2 <;> decide

/-- the only root of length three is 100, and its auxiliary block is the special one -/
theorem threeSpecial (D : Data 2) : Special D := by
  rcases D.kind with ⟨a,_,e,_⟩|a
  · exfalso
    obtain ⟨g0,g1⟩ := tenG D
    obtain ⟨a0,a1,a2⟩ := threeRoot D
    have g2 : D.G 2=true := by
      simp only [P,g0,g1] at e
      revert e;cases D.G 2 <;> decide
    have l := (rank_lt a.py a.px a.pos).mpr a.lt
    simp [value,P,g0,g1,g2,a0,a1,a2] at l
  exact a

/-- **d = 3, exact shapes.** Either every block is 100 or 101, or the word starts `100 11x 10`.
For k≥5 the auxiliary words start `100 110 10y 10`, and nothing is asserted about later blocks. -/
theorem zone_three (D : Data 2) (size : 2≤m) (even : m%2=0) (bw : Big w)
    (pw : Per w (3*(m+1))) (z : D.Zone m w) :
    (∀ j, j≤m → Ten w (3*j)) ∨ Spec w 3 (m+1) := by
  rcases (zone_iff D size even bw pw).mp z with t|a
  · left
    intro j l
    obtain ⟨b,p⟩ := t j l
    exact Ten.move p (tenAlt D b) (by omega)
  exact Or.inr (auxSpec D (threeSpecial D) a)

/-- the exceptional word at n=9 -/
def nine : W := loop 9 (fun i => decide (i=0 ∨ (3≤i ∧ i≤6)))

theorem specNine (s : Spec w 3 3) (pw : Per w 9) (e : w 5=true) : w=nine := by
  apply EqP.all _ pw (loopPer _ _) (by omega)
  have a := s.head
  have b := s.zeros 1 (by omega) (by omega)
  have c := s.zeros 2 (by omega) (by omega)
  have d := s.b2
  have f := s.e2
  have g := s.b3
  have i := s.z3 1 (by omega) (by omega)
  have j := s.last3 rfl
  intro t l
  rcases (show t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8 by omega) with
    r|r|r|r|r|r|r|r|r <;> subst r <;> simp_all [loop]

theorem size3 (d : Nat) (e : m=2) : d*(m+1)=d+d+d := by subst e;omega
theorem size5 (d : Nat) (e : 4≤m) : d+d+d+d+d≤d*(m+1) := by
  have := Nat.mul_le_mul_left d (show 5≤m+1 by omega);omega

/-- **Band-Cycles Lemma 2, sharp form.** A canonical word in a zone has two interior tens,
or it is the single word 100111100 with n=9. -/
theorem zone_coarse (D : Data h) (size : 2≤m) (even : m%2=0) (len : n=(h+1)*(m+1)) (bw : Big w)
    (pw : Per w n) (z : D.Zone m w) :
    (∃ i j, 0<i ∧ i<j ∧ j+3≤n ∧ Ten w i ∧ Ten w j) ∨ (n=9 ∧ w=nine) := by
  have hl := D.long
  have ho := D.odd
  subst len
  have big : h+1+(h+1)+(h+1)≤(h+1)*(m+1) := by
    have := Nat.mul_le_mul_left (h+1) (show 3≤m+1 by omega);omega
  rcases zone_fine D size even bw pw z with r|s
  · exact Or.inl ⟨_,_,by omega,by omega,by omega,r.second,r.third⟩
  have t3 : Ten w (h+1+(h+1)) := ⟨s.b3,s.z3 1 (by omega) (by omega)⟩
  by_cases d : h=2
  · subst d
    cases c : w 5 with
    | false => exact Or.inl ⟨4,6,by omega,by omega,by omega,⟨s.e2,c⟩,t3⟩
    | true =>
      have m2 : m=2 := by
        apply Classical.byContradiction;intro q
        have := s.last2 (by omega)
        rw [show 2+1+(2+1-1)=5 by omega,c] at this;contradiction
      subst m2
      exact Or.inr ⟨rfl,specNine s pw c⟩
  exact Or.inl ⟨h+1,_,by omega,by omega,by omega,⟨s.b2,s.z2 1 (by omega) (by omega)⟩,t3⟩

/-- **Large exponent.** If k≥5 there are three interior tens, so at least four cyclic zero runs. -/
theorem zone_coarse5 (D : Data h) (size : 4≤m) (even : m%2=0) (len : n=(h+1)*(m+1)) (bw : Big w)
    (pw : Per w n) (z : D.Zone m w) :
    ∃ i j l, 0<i ∧ i<j ∧ j<l ∧ l+3≤n ∧ Ten w i ∧ Ten w j ∧ Ten w l := by
  have hl := D.long
  have ho := D.odd
  subst len
  have big := size5 (h+1) size
  rcases zone_fine D (by omega) even bw pw z with r|s
  · exact ⟨_,_,_,by omega,by omega,by omega,by omega,r.second,r.third,r.fourth (by omega)⟩
  have t3 : Ten w (h+1+(h+1)) := ⟨s.b3,s.z3 1 (by omega) (by omega)⟩
  by_cases d : h=2
  · subst d
    exact ⟨4,_,_,by omega,by omega,by omega,by omega,⟨s.e2,s.last2 (by omega)⟩,t3,s.fourth (by omega)⟩
  exact ⟨h+1,_,_,by omega,by omega,by omega,by omega,⟨s.b2,s.z2 1 (by omega) (by omega)⟩,t3,
    s.fourth (by omega)⟩

/-! ### words with three ones, or three zeros -/
/-- A weight-three word in a zone is exactly `(1 0^{d-1})^3`. -/
theorem zone_threeOnes (D : Data h) (size : 2≤m) (even : m%2=0) (len : n=(h+1)*(m+1)) (bw : Big w)
    (pw : Per w n) (z : D.Zone m w) {p q : Nat} (pq : p<q)
    (f : ∀ i, i<n → (w i=true ↔ i=0 ∨ i=p ∨ i=q)) : m=2 ∧ p=h+1 ∧ q=h+1+(h+1) := by
  have hl := D.long
  subst len
  have big : h+1+(h+1)+(h+1)≤(h+1)*(m+1) := by
    have := Nat.mul_le_mul_left (h+1) (show 3≤m+1 by omega);omega
  rcases zone_fine D size even bw pw z with r|s
  · have a := (f _ (by omega)).mp r.second.1
    have b := (f _ (by omega)).mp r.third.1
    refine ⟨?_,by omega,by omega⟩
    apply Classical.byContradiction;intro c
    have := size5 (h+1) (show 4≤m by omega)
    have e := (f _ (by omega)).mp (r.fourth (by omega)).1
    omega
  have a := (f _ (by omega)).mp s.b2
  have b := (f _ (by omega)).mp s.e2
  have c := (f _ (by omega)).mp s.b3
  omega

/-- A word with exactly three zeros in a zone is exactly `(1 0 1^{d-2})^3`. -/
theorem zone_threeZeros (D : Data h) (size : 2≤m) (even : m%2=0) (len : n=(h+1)*(m+1)) (bw : Big w)
    (pw : Per w n) (z : D.Zone m w) {p q r : Nat} (pq : p<q) (qr : q<r)
    (f : ∀ i, i<n → (w i=false ↔ i=p ∨ i=q ∨ i=r)) :
    m=2 ∧ p=1 ∧ q=h+1+1 ∧ r=h+1+(h+1)+1 := by
  have hl := D.long
  have ho := D.odd
  have t := (zone_ten D size even bw (len ▸ pw) z).2
  subst len
  have big : h+1+(h+1)+(h+1)≤(h+1)*(m+1) := by
    have := Nat.mul_le_mul_left (h+1) (show 3≤m+1 by omega);omega
  have t' := (f _ (by omega)).mp t
  rcases zone_fine D size even bw pw z with g|s
  · have a := (f _ (by omega)).mp g.second.2
    have b := (f _ (by omega)).mp g.third.2
    refine ⟨?_,by omega,by omega,by omega⟩
    apply Classical.byContradiction;intro c
    have := size5 (h+1) (show 4≤m by omega)
    have e := (f _ (by omega)).mp (g.fourth (by omega)).2
    omega
  exfalso
  have a := (f _ (by omega)).mp (s.zeros 2 (by omega) (by omega))
  have b := (f _ (by omega)).mp (s.z3 1 (by omega) (by omega))
  by_cases d : h=2
  · subst d
    by_cases c : m=2
    · have e := (f _ (by omega)).mp (s.last3 (by omega))
      omega
    have := size5 (2+1) (show 4≤m by omega)
    have e := (f _ (by omega)).mp (s.fourth (by omega)).2
    omega
  have e := (f _ (by omega)).mp (s.z2 1 (by omega) (by omega))
  omega

/-! ## Adapters to `Safe` -/
theorem safe_of_no_zone (bw : Big w) (pw : Per w n) (w0 : w 0=true)
    (H : ∀ h m (D : Data h), 2≤m → m%2=0 → n=(h+1)*(m+1) → ¬D.Zone m w) : Safe n w :=
  ⟨bw,pw,⟨0,w0⟩,fun J z => H J.h J.m J.D J.size J.even J.len z⟩

/-- Coarse adapter (jobs 02): at most one interior ten, and not 100111100. -/
theorem safe_coarse (bw : Big w) (pw : Per w n) (w0 : w 0=true)
    (one : ∀ i j, 0<i → i<j → j+3≤n → Ten w i → Ten w j → False)
    (ex : n=9 → w≠nine) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  rcases zone_coarse D size even len bw pw z with ⟨i,j,a,b,c,d,e⟩|⟨e,f⟩
  · exact one i j a b c d e
  exact ex e f

/-- The printed form of Lemma 2: the exceptional case is excluded by the suffix test 1100. -/
theorem safe_suffix (bw : Big w) (pw : Per w n) (w0 : w 0=true)
    (one : ∀ i j, 0<i → i<j → j+3≤n → Ten w i → Ten w j → False)
    (ex : ¬(w (n-4)=true ∧ w (n-3)=true ∧ w (n-2)=false ∧ w (n-1)=false)) : Safe n w := by
  apply safe_coarse bw pw w0 one
  rintro rfl rfl
  exact ex (by decide)

/-- Three zero runs are harmless unless 3 divides n. -/
theorem safe_two_interior (bw : Big w) (pw : Per w n) (w0 : w 0=true) (d3 : n%3≠0)
    (two : ∀ i j l, 0<i → i<j → j<l → l+3≤n → Ten w i → Ten w j → Ten w l → False) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  have : m≠2 := by intro e;subst e;omega
  obtain ⟨i,j,l,a,b,c,d,e,f,g⟩ := zone_coarse5 D (by omega) even len bw pw z
  exact two i j l a b c d e f g

/-- Fine adapter (job 04). For d≥5 refute `Reg` and `Spec`; for d=3 refute the two shapes of `zone_three`. -/
theorem safe_fine (bw : Big w) (pw : Per w n) (w0 : w 0=true)
    (five : ∀ d k, n=d*k → 5≤d → d%2=1 → 3≤k → k%2=1 → ¬Reg w d k ∧ ¬Spec w d k)
    (three : ∀ k, n=3*k → 3≤k → k%2=1 → ¬(∀ j, j<k → Ten w (3*j)) ∧ ¬Spec w 3 k) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  by_cases d : h=2
  · subst d
    obtain ⟨a,b⟩ := three (m+1) len (by omega) (by omega)
    rcases zone_three D size even bw (len ▸ pw) z with t|s
    · exact a (fun j l => t j (by omega))
    exact b s
  have hl := D.long
  have ho := D.odd
  obtain ⟨a,b⟩ := five (h+1) (m+1) len (by omega) ho (by omega) (by omega)
  rcases zone_fine D size even bw (len ▸ pw) z with t|s
  · exact a t
  exact b s

theorem safe_threeOnes (bw : Big w) (pw : Per w n) (w0 : w 0=true) {p q : Nat} (pq : p<q)
    (f : ∀ i, i<n → (w i=true ↔ i=0 ∨ i=p ∨ i=q)) (ne : ¬(n=3*p ∧ q=2*p)) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  obtain ⟨a,b,c⟩ := zone_threeOnes D size even len bw pw z pq f
  subst a;exact ne ⟨by omega,by omega⟩

theorem safe_threeZeros (bw : Big w) (pw : Per w n) (w0 : w 0=true) {p q r : Nat} (pq : p<q) (qr : q<r)
    (f : ∀ i, i<n → (w i=false ↔ i=p ∨ i=q ∨ i=r))
    (ne : ¬(p=1 ∧ n+3=3*q ∧ r+1=2*q)) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  obtain ⟨a,b,c,d⟩ := zone_threeZeros D size even len bw pw z pq qr f
  subst a;exact ne ⟨b,by omega,by omega⟩

/-- words that need a direct repair trace: they lie in a zone, so they are never `Safe` -/
theorem root_unsafe (J : Job n) : ¬Safe n J.D.A := fun s => s.2.2.2 J (rootMember J.D J.size)
theorem mate_unsafe (J : Job n) : ¬Safe n (mate J.D) := fun s => s.2.2.2 J (mateMember J.D J.size)

/-! ## Indexing of `tag` -/
/-- `tag n w` is the listed word: it drops the first canonical letter and appends it at the end. -/
theorem tag_letter (w : W) (i : Fin n) : tag n w i=w (1+i.val) := rfl
theorem tag_last (pw : Per w n) (hn : 0<n) : tag n w ⟨n-1,by omega⟩=w 0 := by
  rw [tag_letter]
  change w (1+(n-1))=w 0
  rw [show 1+(n-1)=n+0 by omega];exact pw.atAdd 0

/-! ## Canonicity from local comparisons -/
theorem bigOf (pw : Per w n) (hn : 0<n) (t : Ten w 0)
    (f : ∀ i, 0<i → i<n → Ten w i →
      ∃ k, EqP w (R w i) k ∧ w k≠R w i k ∧ P w (k+1)=true) : Big w := by
  intro i
  rw [←pw.red i]
  have l := Nat.mod_lt i hn
  generalize i%n=q at l
  by_cases q0 : q=0
  · rw [q0,r0];exact irr _
  cases a : w q with
  | false => exact (fbit (by simpa [R] using a) t.1).le
  | true =>
    cases b : w (q+1) with
    | true =>
      refine LtG.le ⟨1,?_,?_,?_⟩
      · exact eq1 (by simpa [R] using a) t.1
      · rw [R,b,t.2];decide
      simp [P,R,a,b]
    | false =>
      obtain ⟨k,e,ne,p⟩ := f q (by omega) l ⟨a,b⟩
      refine LtG.le ⟨k,e.sym,Ne.symm ne,?_⟩
      rw [P,←e.par]
      rw [P] at p
      revert p ne
      cases P w k <;> cases w k <;> cases R w q k <;> decide

theorem oddRun {a : Nat} (w0 : w 0=true) (z : ∀ j, 0<j → j≤a → w j=false) :
    ∀ j, j≤a → P w (j+1)=true := by
  intro j
  induction j with
  | zero => intro _;simp [P,w0]
  | succ j ih => intro l;rw [P,ih (by omega),z _ (by omega) l];rfl

/-- If the first zero run is strictly longer than every other one, the word is canonical. -/
theorem bigLong {a : Nat} (pw : Per w n) (hn : 0<n) (w0 : w 0=true) (ha : 0<a)
    (z : ∀ j, 0<j → j≤a → w j=false)
    (f : ∀ i, 0<i → i<n → Ten w i → ∃ j, 0<j ∧ j≤a ∧ w (i+j)=true) : Big w := by
  apply bigOf pw hn ⟨w0,z 1 (by omega) ha⟩
  intro i i0 il t
  obtain ⟨j,j0,ja,e⟩ := f i i0 il t
  have least : ∀ j, 0<j → j≤a → w (i+j)=true →
      ∃ k, 0<k ∧ k≤a ∧ w (i+k)=true ∧ ∀ l, 0<l → l<k → w (i+l)=false := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro j0 ja e
      by_cases c : ∃ l, 0<l ∧ l<j ∧ w (i+l)=true
      · obtain ⟨l,l0,lj,g⟩ := c;exact ih l lj l0 (by omega) g
      refine ⟨j,j0,ja,e,fun l l0 lj => ?_⟩
      exact Bool.eq_false_iff.mpr (fun g => c ⟨l,l0,lj,g⟩)
  obtain ⟨k,k0,ka,e,g⟩ := least j j0 ja e
  refine ⟨k,?_,?_,oddRun w0 z k ka⟩
  · intro l lk
    by_cases c : l=0
    · subst c;rw [w0,R,Nat.add_zero,t.1]
    rw [z l (by omega) (by omega),R,g l (by omega) lk]
  rw [z k k0 ka,R,e];decide

/-! ## Named families: at most three zero runs -/
/-- `1 0^a 1^b 0^c 1^e` -/
def twoRun (a b c e : Nat) : W :=
  loop (1+a+b+c+e) (fun i => decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ a+b+c<i))
/-- `1 0^a 1^b 0 1^f 0` -/
def threeTail (a b f : Nat) : W :=
  loop (a+b+f+3) (fun i => decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ (a+b+1<i ∧ i≤a+b+1+f)))

section
variable {a b c e f : Nat}
theorem twoL (l : i<1+a+b+c+e) :
    twoRun a b c e i=decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ a+b+c<i) := by
  simp only [twoRun,loop,Nat.mod_eq_of_lt l]
theorem twoEnd : twoRun a b c e (1+a+b+c+e)=true := by simp [twoRun,loop]
theorem twoPer : Per (twoRun a b c e) (1+a+b+c+e) := loopPer _ _

theorem twoTen (_hb : 0<b ∨ c=0) (i0 : 0<i) (l : i<1+a+b+c+e) (t : Ten (twoRun a b c e) i) :
    i=a+b ∧ 0<c ∧ 0<b := by
  obtain ⟨u,v⟩ := t
  rw [twoL l] at u
  have u := of_decide_eq_true u
  by_cases g : i+1<1+a+b+c+e
  · rw [twoL g] at v
    have v := of_decide_eq_false v
    omega
  rw [show i+1=1+a+b+c+e by omega,twoEnd] at v;contradiction

theorem twoBig (ha : 0<a) (hb : 0<b ∨ c=0) (ac : c<a) : Big (twoRun a b c e) := by
  apply bigLong (a:=a) twoPer (by omega) (by rw [twoL (by omega)];simp) ha
  · intro j u v;rw [twoL (by omega)];exact decide_eq_false (by omega)
  intro i i0 l t
  obtain ⟨p,q,r⟩ := twoTen hb i0 l t
  refine ⟨c+1,by omega,by omega,?_⟩
  by_cases g : i+(c+1)<1+a+b+c+e
  · rw [twoL g];exact decide_eq_true (by omega)
  rw [show i+(c+1)=1+a+b+c+e by omega];exact twoEnd

/-- two zero runs, canonical: outside every zone except 100111100 -/
theorem twoSafe (bw : Big (twoRun a b c e)) (hb : 0<b ∨ c=0) (ne : ¬(a=2 ∧ b=4 ∧ c=2 ∧ e=0))
    (len : n=1+a+b+c+e) : Safe n (twoRun a b c e) := by
  subst len
  apply safe_coarse bw twoPer (by rw [twoL (by omega)];simp)
  · intro i j i0 ij l s t
    have := twoTen hb i0 (by omega) s
    have := twoTen hb (by omega) (by omega) t
    omega
  intro n9 eq
  have g : ∀ i, i<9 → ((i=0 ∨ (a<i ∧ i≤a+b) ∨ a+b+c<i) ↔ (i=0 ∨ (3≤i ∧ i≤6))) := by
    intro i l
    have := congrFun eq i
    rw [twoL (by omega)] at this
    simp only [nine,loop,Nat.mod_eq_of_lt l] at this
    exact decide_eq_decide.mp this
  have g2 := g 2 (by omega)
  have g3 := g 3 (by omega)
  have g6 := g 6 (by omega)
  have g7 := g 7 (by omega)
  have g8 := g 8 (by omega)
  omega

theorem twoRun_safe (ha : 0<a) (hb : 0<b ∨ c=0) (ac : c<a) (len : n=1+a+b+c+e) :
    Safe n (twoRun a b c e) := twoSafe (twoBig ha hb ac) hb (by omega) len

/-- equal zero runs, with a block 11: the last source `x⁺_{m-1}` -/
theorem tieBig (ha : 0<a) : Big (twoRun a 2 a 0) := by
  apply bigOf twoPer (by omega)
    ⟨by rw [twoL (by omega)];simp,by rw [twoL (by omega)];exact decide_eq_false (by omega)⟩
  intro i i0 l t
  obtain ⟨p,_,_⟩ := twoTen (Or.inl (by omega)) i0 l t
  subst p
  have w0 : twoRun a 2 a 0 0=true := by rw [twoL (by omega)];simp
  have pz := oddRun (a:=a) w0 (by
    intro j u v;rw [twoL (by omega)];exact decide_eq_false (by omega)) a (Nat.le_refl _)
  have at' : ∀ j, a+2+j<1+a+2+a+0 → twoRun a 2 a 0 (a+2+j)=decide (j=0) := by
    intro j l;rw [twoL l];exact decide_eq_decide.mpr (by omega)
  have wrap : ∀ j, twoRun a 2 a 0 (1+a+2+a+0+j)=twoRun a 2 a 0 j := twoPer.atAdd
  refine ⟨a+2,?_,?_,?_⟩
  · intro j l
    by_cases g : j≤a
    · rw [R,at' j (by omega),twoL (by omega)];exact decide_eq_decide.mpr (by omega)
    have e := wrap 0
    rw [show j=a+1 by omega,R,show a+2+(a+1)=1+a+2+a+0+0 by omega,e,w0,twoL (by omega)]
    exact decide_eq_true (by omega)
  · have e := wrap 1
    rw [R,show a+2+(a+2)=1+a+2+a+0+1 by omega,e,twoL (by omega),twoL (by omega)]
    rw [decide_eq_true (by omega),decide_eq_false (by omega)];decide
  rw [P,P,pz,twoL (by omega),twoL (by omega),decide_eq_true (by omega),decide_eq_true (by omega)]
  rfl

theorem threeL (l : i<a+b+f+3) :
    threeTail a b f i=decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ (a+b+1<i ∧ i≤a+b+1+f)) := by
  simp only [threeTail,loop,Nat.mod_eq_of_lt l]
theorem threeEnd : threeTail a b f (a+b+f+3)=true := by simp [threeTail,loop]
theorem threePer : Per (threeTail a b f) (a+b+f+3) := loopPer _ _
theorem threeTen (_hb : 0<b) (hf : 0<f) (i0 : 0<i) (l : i<a+b+f+3) (t : Ten (threeTail a b f) i) :
    i=a+b ∨ i=a+b+1+f := by
  obtain ⟨u,v⟩ := t
  rw [threeL l] at u
  have u := of_decide_eq_true u
  by_cases g : i+1<a+b+f+3
  · rw [threeL g] at v
    have v := of_decide_eq_false v
    omega
  omega

theorem threeBig (ha : 2≤a) (hb : 0<b) (hf : 0<f) : Big (threeTail a b f) := by
  apply bigLong (a:=a) threePer (by omega) (by rw [threeL (by omega)];simp) (by omega)
  · intro j u v;rw [threeL (by omega)];exact decide_eq_false (by omega)
  intro i i0 l t
  refine ⟨2,by omega,ha,?_⟩
  rcases threeTen hb hf i0 l t with p|p
  · rw [threeL (by omega)];exact decide_eq_true (by omega)
  rw [show i+2=a+b+f+3 by omega];exact threeEnd

theorem threeSafe (bw : Big (threeTail a b f)) (hb : 0<b) (hf : 0<f) (len : n=a+b+f+3) :
    Safe n (threeTail a b f) := by
  subst len
  apply safe_suffix bw threePer (by rw [threeL (by omega)];simp)
  · intro i j i0 ij l s t
    have := threeTen hb hf i0 (by omega) s
    have := threeTen hb hf (by omega) (by omega) t
    omega
  rintro ⟨_,_,q,_⟩
  rw [threeL (by omega)] at q
  exact of_decide_eq_false q (by omega)

/-- parity of `1 0 1^t` -/
theorem flatPar (w0 : w 0=true) (w1 : w 1=false) :
    ∀ t, (∀ j, j<t → w (2+j)=true) → P w (2+t)=decide (t%2=0) := by
  intro t
  induction t with
  | zero => intro _;simp [P,w0,w1]
  | succ t ih =>
    intro g
    rw [show 2+(t+1)=2+t+1 by omega,P,ih (fun j l => g j (by omega)),g t (by omega)]
    by_cases c : t%2=0
    · simp [c,show (t+1)%2=1 by omega]
    simp [c,show (t+1)%2=0 by omega]

/-- Comparison at index 3: `1011...` beats `1010...`. -/
theorem beat3 (t : Ten w 0) (w2 : w 2=true) (w3 : w 3=true) (u : Ten w i)
    (i2 : w (i+2)=true) (i3 : w (i+3)=false) :
    ∃ k, EqP w (R w i) k ∧ w k≠R w i k ∧ P w (k+1)=true := by
  refine ⟨3,?_,?_,?_⟩
  · intro j l
    rcases (show j=0∨j=1∨j=2 by omega) with r|r|r <;> subst r
    · rw [t.1,R,Nat.add_zero,u.1]
    · rw [t.2,R,u.2]
    rw [w2,R,i2]
  · rw [w3,R,i3];decide
  have a := t.1
  have b := t.2
  simp [P,a,b,w2,w3]

/-- `1 0 1^b 0` with b even, b≥2 -/
theorem flatBig (hb : 2≤b) : Big (twoRun 1 b 1 0) := by
  have T : Ten (twoRun 1 b 1 0) 0 :=
    ⟨by rw [twoL (by omega)];simp,by rw [twoL (by omega)];exact decide_eq_false (by omega)⟩
  apply bigOf twoPer (by omega) T
  intro i i0 l t
  obtain ⟨p,_,_⟩ := twoTen (Or.inl (by omega)) i0 l t
  apply beat3 T (by rw [twoL (by omega)];exact decide_eq_true (by omega))
    (by rw [twoL (by omega)];exact decide_eq_true (by omega)) t
  · rw [show i+2=1+1+b+1+0 by omega];exact twoEnd
  rw [show i+3=1+1+b+1+0+1 by omega,twoPer.atAdd];exact T.2

/-- `1 0 1^b 0 1 0` with b≥2: successor of the first r=1 pivot -/
theorem flatTailBig (hb : 2≤b) : Big (threeTail 1 b 1) := by
  have T : Ten (threeTail 1 b 1) 0 :=
    ⟨by rw [threeL (by omega)];simp,by rw [threeL (by omega)];exact decide_eq_false (by omega)⟩
  apply bigOf threePer (by omega) T
  intro i i0 l t
  apply beat3 T (by rw [threeL (by omega)];exact decide_eq_true (by omega))
    (by rw [threeL (by omega)];exact decide_eq_true (by omega)) t
  · rcases threeTen (by omega) (by omega) i0 l t with p|p
    · rw [threeL (by omega)];exact decide_eq_true (by omega)
    rw [show i+2=1+b+1+3 by omega];exact threeEnd
  rcases threeTen (by omega) (by omega) i0 l t with p|p
  · rw [threeL (by omega)];exact decide_eq_false (by omega)
  rw [show i+3=1+b+1+3+1 by omega,threePer.atAdd];exact T.2

/-- `1 0 1^b 0 1 1` with b even, b≥2: the first r=1 pivot -/
theorem firstBig (hb : 2≤b) (even : b%2=0) : Big (twoRun 1 b 1 2) := by
  have T : Ten (twoRun 1 b 1 2) 0 :=
    ⟨by rw [twoL (by omega)];simp,by rw [twoL (by omega)];exact decide_eq_false (by omega)⟩
  apply bigOf twoPer (by omega) T
  intro i i0 l t
  obtain ⟨p,_,_⟩ := twoTen (Or.inl (by omega)) i0 l t
  have one : ∀ j, j<b → twoRun 1 b 1 2 (2+j)=true := by
    intro j l;rw [twoL (by omega)];exact decide_eq_true (by omega)
  have i2 : twoRun 1 b 1 2 (i+2)=true := by rw [twoL (by omega)];exact decide_eq_true (by omega)
  have i3 : twoRun 1 b 1 2 (i+3)=true := by rw [twoL (by omega)];exact decide_eq_true (by omega)
  have i4 : twoRun 1 b 1 2 (i+4)=true := by rw [show i+4=1+1+b+1+2 by omega];exact twoEnd
  have i5 : twoRun 1 b 1 2 (i+5)=false := by
    rw [show i+5=1+1+b+1+2+1 by omega,twoPer.atAdd];exact T.2
  have pre : ∀ k, k≤b+2 → k≤5 → EqP (twoRun 1 b 1 2) (R (twoRun 1 b 1 2) i) k := by
    intro k kb k5 j l
    rcases (show j=0∨j=1∨j=2∨j=3∨j=4 by omega) with r|r|r|r|r <;> subst r
    · rw [T.1,R,Nat.add_zero,t.1]
    · rw [T.2,R,t.2]
    · rw [R,i2];exact one 0 (by omega)
    · rw [R,i3];exact one 1 (by omega)
    rw [R,i4];exact one 2 (by omega)
  by_cases c : b=2
  · subst c
    refine ⟨4,pre 4 (by omega) (by omega),?_,?_⟩
    · rw [R,i4,twoL (by omega),decide_eq_false (by omega)];decide
    rw [P,flatPar T.1 T.2 2 one,twoL (by omega)];decide
  refine ⟨5,pre 5 (by omega) (by omega),?_,?_⟩
  · rw [R,i5];change twoRun 1 b 1 2 (2+3)≠false;rw [one 3 (by omega)];decide
  exact flatPar T.1 T.2 4 (fun j l => one j (by omega))
end

/-! ### r = 3 boundary sources, unconditional -/
theorem source_sigma (hn : 7≤n) : Safe n (twoRun (n-3) 2 0 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
/-- `x⁺_c`, run list `[1,n-3-c,2,c]`, for all `1≤c≤m-1`, `n=2m+1` (the tie c=m-1 included) -/
theorem source_plus {m c : Nat} (hn : n=2*m+1) (c0 : 1≤c) (cm : c≤m-1) :
    Safe n (twoRun (n-3-c) 2 c 0) := by
  by_cases t : c=m-1
  · rw [show n-3-c=c by omega]
    exact twoSafe (tieBig (by omega)) (by omega) (by omega) (by omega)
  exact twoRun_safe (by omega) (by omega) (by omega) (by omega)
/-- `x⁻_c`, run list `[2,n-3-c,1,c]`, for `1≤c≤m-2` -/
theorem source_minus {m c : Nat} (hn : n=2*m+1) (c0 : 1≤c) (cm : c≤m-2) :
    Safe n (twoRun (n-3-c) 1 c 1) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)

/-! ### pivots of Band-Cycles Theorem 1, unconditional -/
theorem end_one (hn : 5≤n) : Safe n (twoRun (n-1) 0 0 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
theorem end_two (hn : 5≤n) : Safe n (twoRun (n-2) 1 0 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
theorem end_top (hn : 5≤n) : Safe n (twoRun 1 (n-2) 0 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
theorem end_second (hn : 5≤n) : Safe n (twoRun 1 (n-3) 1 0) :=
  twoSafe (flatBig (by omega)) (by omega) (by omega) (by omega)
/-- r=2, `Â_z = 1 0^z 1^{n-z-2} 0` -/
theorem pivotA {z : Nat} (z2 : 2≤z) (zn : z≤n-3) (hn : 5≤n) : Safe n (twoRun z (n-z-2) 1 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
/-- r=2, `B̂_z = 1 0^z 1^{n-z-4} 0 1 0` -/
theorem pivotB {z : Nat} (z2 : 2≤z) (zn : z≤n-5) (hn : 7≤n) : Safe n (threeTail z (n-z-4) 1) :=
  threeSafe (threeBig z2 (by omega) (by omega)) (by omega) (by omega) (by omega)
/-- r=2, `B̂_{n-3} = 1 0^{n-4} 1 1 0` -/
theorem pivotB_last (hn : 7≤n) : Safe n (twoRun (n-4) 2 1 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
/-- r=1, first pivot `1 0 1^{n-5} 0 1 1` and the word `1 0 1^{n-5} 0 1 0` -/
theorem pivotFirst (hn : 7≤n) (odd : n%2=1) :
    Safe n (twoRun 1 (n-5) 1 2) ∧ Safe n (threeTail 1 (n-5) 1) :=
  ⟨twoSafe (firstBig (by omega) (by omega)) (by omega) (by omega) (by omega),
   threeSafe (flatTailBig (by omega)) (by omega) (by omega) (by omega)⟩
/-- r=1, `1 0^z 1 0 1^{n-z-3}` -/
theorem pivotR1 {z : Nat} (z3 : 3≤z) (zn : z≤n-4) (hn : 7≤n) : Safe n (twoRun z 1 1 (n-z-3)) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)
/-- r=1, last letter cleared: `1 0^z 1 0 1^{n-z-4} 0`, and `1 0^{n-4} 1 0 0` for z=n-4 -/
theorem pivotR1_next {z : Nat} (z3 : 3≤z) (zn : z≤n-5) (hn : 7≤n) :
    Safe n (threeTail z 1 (n-z-4)) :=
  threeSafe (threeBig (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
theorem pivotR1_last (hn : 7≤n) : Safe n (twoRun (n-4) 1 2 0) :=
  twoRun_safe (by omega) (by omega) (by omega) (by omega)

/-! ## Words that do lie in zones -/
def spike (d : Nat) : W := loop d (fun i => decide (i=0))

theorem spikeData (long : 2≤h) (odd : (h+1)%2=1) : ∃ D : Data h, D.A=spike (h+1) := by
  have s0 : spike (h+1) 0=true := by simp [spike,loop]
  have z : ∀ i, 0<i → i<h+1 → spike (h+1) i=false := by
    intro i a b;simp [spike,loop,Nat.mod_eq_of_lt b];omega
  apply prepare (h:=h) _ _ _ long odd
  · refine ⟨by omega,loopPer _ _,fun i a p => ?_⟩
    have e := congrFun p 0
    rw [R,Nat.add_zero,s0] at e
    have e := of_decide_eq_true e
    exact Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero e)
  · apply bigOf (loopPer _ _) (Nat.succ_pos h) ⟨s0,z 1 (by omega) (by omega)⟩
    intro i a b t
    have u := t.1;change spike (h+1) i=true at u
    rw [z i a b] at u;contradiction
  exact oddRun (a:=h) s0 (fun j a b => z j a (by omega)) h (Nat.le_refl _)

/-- `(1 0^{d-1})^k` is in a zone for all odd d≥3, k≥3. At k=3 it has weight three and three zero runs. -/
theorem spike_unsafe {d k : Nat} (d3 : 3≤d) (do' : d%2=1) (k3 : 3≤k) (ko : k%2=1) :
    ¬Safe (d*k) (spike d) := by
  obtain ⟨h,rfl⟩ : ∃ h, d=h+1 := ⟨d-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  obtain ⟨D,e⟩ := spikeData (show 2≤h by omega) do'
  rw [←e]
  exact root_unsafe (n:=(h+1)*(m+1)) ⟨h,m,D,by omega,by omega,rfl⟩

theorem spike21 : ¬Safe 21 (spike 7) :=
  spike_unsafe (d:=7) (k:=3) (by omega) (by omega) (by omega) (by omega)

/-- For 3 ∣ n, n=3d, d≥5, the root `A = 1 0 1^{d-3} 0` exists, and `B³`, `ABA` and the lower short auxiliary
word (`CBA` in the notation of Stage 9) are all in its zones. These edges need a direct repair trace. -/
theorem ringData {d : Nat} (d5 : 5≤d) (odd : d%2=1) :
    ∃ D : Data (d-1), D.A=twoRun 1 (d-3) 1 0 := by
  have E : 1+1+(d-3)+1+0=d-1+1 := by omega
  have T : Ten (twoRun 1 (d-3) 1 0) 0 :=
    ⟨by rw [twoL (by omega)];simp,by rw [twoL (by omega)];exact decide_eq_false (by omega)⟩
  have per : Per (twoRun 1 (d-3) 1 0) (d-1+1) := E ▸ twoPer
  apply prepare _ (flatBig (by omega)) _ (by omega) (by omega)
  · refine ⟨by omega,per,fun i a p => ?_⟩
    apply Classical.byContradiction;intro lt
    have t : Ten (twoRun 1 (d-3) 1 0) i := by
      have a := congrFun p 0
      have b := congrFun p 1
      exact ⟨a.trans T.1,b.trans T.2⟩
    obtain ⟨q,_,_⟩ := twoTen (Or.inl (by omega)) a (by omega) t
    have c := congrFun p 3
    rw [R,show i+3=1+1+(d-3)+1+0+1 by omega,twoPer.atAdd,T.2,twoL (by omega)] at c
    have := of_decide_eq_false c.symm
    omega
  have one := flatPar T.1 T.2 (d-3) (fun j l => by rw [twoL (by omega)];exact decide_eq_true (by omega))
  rw [show 2+(d-3)=d-1 by omega,decide_eq_true (by omega)] at one
  rw [P,one,twoL (by omega),decide_eq_false (by omega)];rfl

theorem short_exceptions (D : Data h) (len : n=(h+1)*(2+1)) :
    ¬Safe n (mate D) ∧ ¬Safe n (D.tailW 2 false) ∧ ¬Safe n (D.seg 3 1 false) ∧
      ¬Safe n (D.seg 3 2 false) := by
  let J : Job n := ⟨h,2,D,by omega,by omega,len⟩
  refine ⟨mate_unsafe J,fun s => s.2.2.2 J ?_,fun s => s.2.2.2 J ?_,fun s => s.2.2.2 J ?_⟩
  · exact .terminal ((D.tert 2).lt.tr (D.tAhead (by omega))).le (D.tCut (by omega)).lt.le
  · exact .short rfl (irr _) (D.firstCut (m:=2) (by omega) (by omega)).lt.le
  exact .short rfl (D.firstCut (m:=2) (by omega) (by omega)).lt.le (irr _)

/-! ### Refutation of the d=3 run-count claim -/
/-- `100 110 100 100 111` -/
def few : W := loop 15 (fun i => decide (i=0∨i=3∨i=4∨i=6∨i=9∨i=12∨i=13∨i=14))

/-- `few` is canonical, 15-periodic and in the long auxiliary zone of the root 100 (d=3, k=5), but it has only
four zero runs and its last block is 111. So "for d=3 every block is 100, 101 or 110, hence at least k zero
runs" (Stage 9 §2.2, P2) is false. -/
theorem few_counterexample :
    Big few ∧ Per few 15 ∧ (∃ D : Data 2, D.A=spike 3 ∧ D.Zone 4 few) ∧
    ((List.range 15).filter (fun i => few i && !few (i+1))).length=4 ∧
    few 12=true ∧ few 13=true ∧ few 14=true ∧ ¬Safe 15 few := by
  have pw : Per few 15 := loopPer _ _
  have bw : Big few := by
    intro i
    rw [←pw.red i]
    have l := Nat.mod_lt i (show 0<15 by omega)
    generalize i%15=q at l
    intro c
    have := (rank_lt pw (pw.rot q) (by omega)).mpr c
    have all : ∀ q, q<15 → value (R few q) 15≤value few 15 := by decide
    exact Nat.not_lt_of_ge (all q l) this
  obtain ⟨D,e⟩ := spikeData (h:=2) (by omega) (by omega)
  obtain ⟨g,_,H⟩ := threeSpecial D
  have lb : LongBlocks D 4 few := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [g,e];unfold EqP;decide
    · rw [H,e];unfold EqP;decide
    · rw [e];unfold EqP;decide
    unfold mate;rw [e];decide
  have z : D.Zone 4 few := (zone_iff D (by omega) (by omega) bw pw).mpr (Or.inr (Or.inr ⟨by omega,lb⟩))
  exact ⟨bw,pw,⟨D,e,z⟩,by decide,by decide,by decide,by decide,
    fun s => s.2.2.2 ⟨2,4,D,by omega,by omega,rfl⟩ z⟩

/-! ## Run lists
A canonical word is given by pairs `(o,z)` (o ones, then z zeros, all positive, the first pair having `o=1`)
followed by `e` final ones. This is the zero-run-first form used by the Stage 9 families. -/
abbrev Runs := List (Nat × Nat)
def runS (n : Nat) (L : Runs) (e : Nat) : W :=
  loop n (fun i => (RunWords.word L ++ List.replicate e true).getD i false)

/-- the zero run of length `z` whose preceding 1 has index `i` -/
def At (L : Runs) (i z : Nat) : Prop :=
  ∃ pre o post, L=pre++(o,z)::post ∧ i+1=RunWords.size pre+o

structure RunForm (n : Nat) (L : Runs) (e : Nat) : Prop where
  len : n=RunWords.size L+e
  pos : ∀ p ∈ L, 0<p.1 ∧ 0<p.2
  ne : L≠[]

section
variable {L pre post : Runs} {o z e : Nat}

theorem size_split : RunWords.size (pre++(o,z)::post)=RunWords.size pre+(o+z)+RunWords.size post := by
  simp [RunWords.size,Nat.add_assoc]

theorem runLetter {t : List Bool} (l : j<o+z) :
    (RunWords.word (pre++(o,z)::post) ++ t).getD (RunWords.size pre+j) false=decide (j<o) := by
  have g : (RunWords.word pre).length=RunWords.size pre := RunWords.runs_length pre
  rw [RunWords.word_append,RunWords.word_cons,List.append_assoc,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),g,Nat.add_sub_cancel_left]
  unfold RunWords.block
  by_cases a : j<o
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left (by simpa using a)]
    simp [a]
  rw [List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp;omega),
    List.getElem?_append_left (by simp;omega)]
  simp [a,show j-o<z by omega]

theorem RunForm.zero (r : RunForm n L e) : 0<n := by
  have := r.len
  obtain ⟨p,L',rfl⟩ := List.exists_cons_of_ne_nil r.ne
  have := r.pos p (by simp)
  simp [RunWords.size] at *;omega

theorem RunForm.letter (r : RunForm n (pre++(o,z)::post) e) (l : j<o+z) :
    runS n (pre++(o,z)::post) e (RunWords.size pre+j)=decide (j<o) := by
  have g := r.len
  rw [size_split] at g
  unfold runS loop
  rw [Nat.mod_eq_of_lt (by omega)];exact runLetter l

theorem RunForm.per : Per (runS n L e) n := loopPer _ _

theorem RunForm.head (r : RunForm n L e) : runS n L e 0=true := by
  obtain ⟨⟨o,z⟩,L',rfl⟩ := List.exists_cons_of_ne_nil r.ne
  have p := r.pos (o,z) (by simp)
  have q := RunForm.letter (pre:=[]) (j:=0) r (by omega)
  simpa [RunWords.size,p.1] using q

theorem RunForm.last (r : RunForm n L e) (a : RunWords.size L≤i) (b : i≤n) :
    runS n L e i=true := by
  by_cases c : i=n
  · rw [c];exact (RunForm.per.atAdd 0).trans r.head
  unfold runS loop
  have g := RunWords.runs_length L
  have := r.len
  rw [Nat.mod_eq_of_lt (by omega)]
  change (RunWords.word L ++ List.replicate e true).getD i false=true
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),g]
  simp [show i-RunWords.size L<e by omega]

theorem locateRun : ∀ (L : Runs) (i : Nat), i<RunWords.size L →
    ∃ pre o z post j, L=pre++(o,z)::post ∧ i=RunWords.size pre+j ∧ j<o+z := by
  intro L
  induction L with
  | nil => intro i l;simp [RunWords.size] at l
  | cons p L ih =>
    obtain ⟨o,z⟩ := p
    intro i l
    by_cases c : i<o+z
    · exact ⟨[],o,z,L,i,rfl,by simp [RunWords.size],c⟩
    have s : RunWords.size ((o,z)::L)=o+z+RunWords.size L := by simp [RunWords.size]
    obtain ⟨pre,o',z',post,j,a,b,d⟩ := ih (i-(o+z)) (by omega)
    refine ⟨(o,z)::pre,o',z',post,j,by rw [a];rfl,?_,d⟩
    have : RunWords.size ((o,z)::pre)=o+z+RunWords.size pre := by simp [RunWords.size]
    omega

/-- every 10 comes from a run -/
theorem RunForm.ten (r : RunForm n L e) (l : i<n) (t : Ten (runS n L e) i) : ∃ z, At L i z := by
  by_cases c : i<RunWords.size L
  · obtain ⟨pre,o,z,post,j,rfl,rfl,d⟩ := locateRun L i c
    have a := t.1
    rw [r.letter d] at a
    have a := of_decide_eq_true a
    refine ⟨z,pre,o,post,rfl,?_⟩
    apply Classical.byContradiction;intro q
    have b := t.2
    rw [Nat.add_assoc,r.letter (by omega)] at b
    have := of_decide_eq_false b
    omega
  have := t.2
  rw [r.last (by omega) (by omega)] at this;contradiction

theorem RunForm.zeros (r : RunForm n L e) (a : At L i z) :
    (∀ j, j<z → runS n L e (i+1+j)=false) ∧ runS n L e (i+1+z)=true ∧ i+1+z≤n ∧ 0<z := by
  obtain ⟨pre,o,post,rfl,g⟩ := a
  have p := r.pos (o,z) (by simp)
  have len := r.len
  rw [size_split] at len
  refine ⟨fun j l => ?_,?_,by omega,p.2⟩
  · rw [g,Nat.add_assoc,r.letter (by omega)];exact decide_eq_false (by omega)
  cases post with
  | nil =>
    apply r.last _ (by omega)
    rw [size_split];simp [RunWords.size] at *;omega
  | cons q post =>
    obtain ⟨o',z'⟩ := q
    have p' := r.pos (o',z') (by simp)
    have r' : RunForm n ((pre++[(o,z)])++(o',z')::post) e := by simpa using r
    have h := r'.letter (j:=0) (by omega)
    rw [show pre++(o,z)::(o',z')::post=(pre++[(o,z)])++(o',z')::post by simp]
    rw [show i+1+z=RunWords.size (pre++[(o,z)])+0 by simp [RunWords.size] at *;omega,h]
    exact decide_eq_true p'.1

/-- the length of a zero run is read off from the letters -/
theorem RunForm.exact (r : RunForm n L e) (a : At L i z) {s : Nat}
    (f : ∀ j, j<s → runS n L e (i+1+j)=false) (g : runS n L e (i+1+s)=true) : z=s := by
  obtain ⟨u,v,_,_⟩ := r.zeros a
  rcases Nat.lt_trichotomy z s with l|l|l
  · rw [f z l] at v;contradiction
  · exact l
  rw [u s l] at g;contradiction

theorem RunForm.atLeast (r : RunForm n L e) (a : At L i z) {s : Nat}
    (f : ∀ j, j<s → runS n L e (i+1+j)=false) : s≤z := by
  apply Nat.le_of_not_lt;intro l
  have := (r.zeros a).2.1
  rw [f z l] at this;contradiction

/-- **Run-list adapter.** Every premise except the letter agreement is linear arithmetic about the run list.
* `reg`: zero runs starting at d and 2d (and 3d when k≥5) that are equal or both at least d-2; the last two
  premises, blocks 2 and 3 agreeing on d-1 letters and the first block agreeing with them or being even, are
  needed only when k=3;
* `spec`: runs d-1, d-3, ≥d-2 starting at 0, d, 2d;
* `flat`, `three`: the two shapes for d=3 (`n≥11`, so k≥5). -/
theorem safe_runs (r : RunForm n L e) (n11 : 11≤n) (bw : Big (runS n L e))
    (reg : ∀ d k z z', n=d*k → 5≤d → d%2=1 → 3≤k → k%2=1 → At L d z → At L (d+d) z' →
      (z=z' ∨ (d-2≤z ∧ d-2≤z')) → (5≤k → ∃ u, At L (d+d+d) u) →
      EqP (R (runS n L e) d) (R (runS n L e) (d+d)) (d-1) →
      (EqP (runS n L e) (R (runS n L e) d) (d-1) ∨ P (runS n L e) d=false) → False)
    (spec : ∀ d k z', n=d*k → 5≤d → d%2=1 → 3≤k → k%2=1 → At L 0 (d-1) → At L d (d-3) →
      At L (d+d) z' → d-2≤z' → (5≤k → ∃ u, At L (d+d+d) u) → False)
    (flat : ∀ k, n=3*k → 5≤k → k%2=1 → (∀ j, j<k → ∃ u, At L (3*j) u) → False)
    (three : n%3=0 → At L 0 2 → At L 4 1 → (∃ u, At L 6 u) → (∃ u, At L 9 u) → False) :
    Safe n (runS n L e) := by
  apply safe_fine bw RunForm.per r.head
  · intro d k len d5 odd k3 ko
    have big : d+d+d≤n := by
      have := Nat.mul_le_mul_left d k3;omega
    have big5 : 5≤k → d+d+d+d+d≤n := by
      intro q;have := Nat.mul_le_mul_left d q;omega
    constructor
    · intro s
      obtain ⟨z,a⟩ := r.ten (by omega) s.second
      obtain ⟨z',b⟩ := r.ten (by omega) s.third
      refine reg d k z z' len d5 odd k3 ko a b ?_
        (fun q => r.ten (by have := big5 q;omega) (s.fourth q)) s.echo s.front
      obtain ⟨f,g,_,_⟩ := r.zeros a
      obtain ⟨f',g',_,_⟩ := r.zeros b
      rcases Nat.lt_trichotomy z z' with l|l|l
      · right
        have : d-2≤z := by
          apply Nat.le_of_not_lt;intro q
          have c := s.echo (1+z) (by omega)
          rw [R,R,←Nat.add_assoc,←Nat.add_assoc,g,f' z l] at c;contradiction
        omega
      · exact Or.inl l
      right
      have : d-2≤z' := by
        apply Nat.le_of_not_lt;intro q
        have c := s.echo (1+z') (by omega)
        rw [R,R,←Nat.add_assoc,←Nat.add_assoc,g',f z' l] at c;contradiction
      omega
    intro s
    obtain ⟨z0,a⟩ := r.ten (i:=0) (by omega) ⟨s.head,s.zeros 1 (by omega) (by omega)⟩
    obtain ⟨z,b⟩ := r.ten (by omega) ⟨s.b2,s.z2 1 (by omega) (by omega)⟩
    obtain ⟨z',c⟩ := r.ten (by omega) ⟨s.b3,s.z3 1 (by omega) (by omega)⟩
    have e0 : z0=d-1 := r.exact a (fun j l => s.zeros _ (by omega) (by omega))
      (by rw [show 0+1+(d-1)=d by omega];exact s.b2)
    have e1 : z=d-3 := r.exact b (fun j l => by
        rw [Nat.add_assoc];exact s.z2 _ (by omega) (by omega))
      (by rw [show d+1+(d-3)=d+(d-2) by omega];exact s.e2)
    have e2 : d-2≤z' := r.atLeast c (fun j l => by
        rw [Nat.add_assoc];exact s.z3 _ (by omega) (by omega))
    subst e0 e1
    exact spec d k z' len d5 odd k3 ko a b c e2 (fun q => r.ten (by have := big5 q;omega) (s.fourth q))
  intro k len k3 ko
  have k5 : 5≤k := by omega
  constructor
  · intro t
    exact flat k len k5 ko (fun j l => r.ten (by omega) (t j l))
  intro s
  obtain ⟨z0,a⟩ := r.ten (i:=0) (by omega) ⟨s.head,s.zeros 1 (by omega) (by omega)⟩
  obtain ⟨z,b⟩ := r.ten (i:=4) (by omega) ⟨s.e2,s.last2 k5⟩
  have e0 : z0=2 := r.exact a (fun j l => s.zeros _ (by omega) (by omega)) s.b2
  have e1 : z=1 := r.exact b (fun j l => by rw [show j=0 by omega];exact s.last2 k5) s.b3
  subst e0 e1
  exact three (by omega) a b (r.ten (by omega) ⟨s.b3,s.z3 1 (by omega) (by omega)⟩)
    (r.ten (by omega) (s.fourth k5))
end

theorem nodupLe {α : Type} [BEq α] [LawfulBEq α] : ∀ (l r : List α), l.Nodup → l ⊆ r → l.length≤r.length := by
  intro l
  induction l with
  | nil => intro r _ _;simp
  | cons x l ih =>
    intro r nd sub
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have mx := sub (List.mem_cons_self (a:=x) (l:=l))
    have := ih (r.erase x) b (fun y hy => (List.mem_erase_of_ne (by
      rintro rfl;exact a hy)).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem mx] at this
    have := List.length_pos_of_mem mx
    simp;omega

/-- fewer zero runs than n/3 excludes the all-100/101 shape -/
theorem flat_count {L : Runs} : ∀ k, (∀ j, j<k → ∃ u, At L (3*j) u) → k≤L.length := by
  intro k f
  have inj : ∀ {i j z z' : Nat}, i≠j → ∀ {p q : Nat}, (∃ o post, L=L.take p++(o,z)::post ∧
      L[p]? =some (o,z) ∧ i+1=RunWords.size (L.take p)+o) → (∃ o post, L=L.take q++(o,z')::post ∧
      L[q]? =some (o,z') ∧ j+1=RunWords.size (L.take q)+o) → p≠q := by
    rintro i j z z' ne p q ⟨o,_,_,a,b⟩ ⟨o',_,_,c,d⟩ e
    subst e
    rw [a] at c
    simp at c
    omega
  have pick : ∀ j, j<k → ∃ p, p<L.length ∧ ∃ z o post, L=L.take p++(o,z)::post ∧
      L[p]? =some (o,z) ∧ 3*j+1=RunWords.size (L.take p)+o := by
    intro j l
    obtain ⟨z,pre,o,post,e,g⟩ := f j l
    have t : L.take pre.length=pre := by rw [e];simp
    refine ⟨pre.length,by rw [e];simp,z,o,post,by rw [t];exact e,by rw [e];simp,by rw [t];exact g⟩
  -- pigeonhole
  have hole : ∀ k N (F : Nat → Nat), (∀ j, j<k → F j<N) → (∀ i j, i<k → j<k → i≠j → F i≠F j) → k≤N := by
    intro k N F a b
    have nd : ((List.range k).map F).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=k))
      intro i j hi hj ne
      exact b i j (List.mem_range.mp hi) (List.mem_range.mp hj) ne
    have sub : ((List.range k).map F) ⊆ List.range N := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (a j (List.mem_range.mp hj))
    simpa using nodupLe _ _ nd sub
  classical
  let F : Nat → Nat := fun j => if l : j<k then Classical.choose (pick j l) else 0
  apply hole k L.length F
  · intro j l
    simp only [F,dif_pos l];exact (Classical.choose_spec (pick j l)).1
  intro i j hi hj ne
  simp only [F,dif_pos hi,dif_pos hj]
  obtain ⟨z,s⟩ := (Classical.choose_spec (pick i hi)).2
  obtain ⟨z',s'⟩ := (Classical.choose_spec (pick j hj)).2
  exact inj (i:=3*i) (j:=3*j) (by omega) s s'

/-- positions in an explicit run list, for reduction to `omega` -/
theorem at_cons {L : Runs} {o z i u : Nat} (v : ∀ p ∈ L, 0<p.1 ∧ 0<p.2) :
    At ((o,z)::L) i u ↔ (u=z ∧ i+1=o) ∨ (o+z≤i ∧ At L (i-(o+z)) u) := by
  have sz : ∀ pre : Runs, RunWords.size ((o,z)::pre)=o+z+RunWords.size pre := by
    intro pre;simp [RunWords.size]
  constructor
  · rintro ⟨pre,o',post,e,g⟩
    cases pre with
    | nil =>
      simp at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      exact Or.inl ⟨rfl,by simpa [RunWords.size] using g⟩
    | cons p pre =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      have := (v (o',u) (by simp)).1
      rw [sz] at g
      exact Or.inr ⟨by omega,pre,o',post,rfl,by omega⟩
  rintro (⟨rfl,g⟩|⟨c,pre,o',post,rfl,g⟩)
  · exact ⟨[],o,L,rfl,by simpa [RunWords.size] using g⟩
  exact ⟨(o,z)::pre,o',post,rfl,by rw [sz];omega⟩
theorem at_nil {i u : Nat} : ¬At [] i u := by
  rintro ⟨pre,_,_,e,_⟩;simp at e

/-- canonicity when the first zero run is strictly longest -/
theorem runsBig {n z e : Nat} {L : Runs} (r : RunForm n ((1,z)::L) e) (m : ∀ p ∈ L, p.2<z) :
    Big (runS n ((1,z)::L) e) := by
  have a0 : At ((1,z)::L) 0 z := ⟨[],1,L,rfl,by simp [RunWords.size]⟩
  obtain ⟨f,_,_,z0⟩ := r.zeros a0
  apply bigLong (a:=z) RunForm.per r.zero r.head z0
  · intro j a b
    have := f (j-1) (by omega)
    rwa [show 0+1+(j-1)=j by omega] at this
  intro i i0 l t
  obtain ⟨u,a⟩ := r.ten l t
  obtain ⟨_,g,_,_⟩ := r.zeros a
  have : u<z := by
    rcases (at_cons (fun p hp => r.pos p (List.mem_cons_of_mem _ hp))).mp a with ⟨_,q⟩|⟨_,pre,o,post,q,_⟩
    · omega
    exact m (o,u) (by rw [q];simp)
  exact ⟨1+u,by omega,by omega,by rwa [Nat.add_assoc] at g⟩

/-- Worked instance for job 04: the Stage 9 leg family S1c, run list `[2+2t, n-9-2t, 3, 1, 2, 1]`,
is `Safe` for every n≥17 (canonicity included). -/
theorem family_S1c {n t : Nat} (hn : 17≤n) (ht : 2≤n-9-2*t) :
    Safe n (runS n [(1,n-9-2*t),(3,1),(2,1)] (1+2*t)) := by
  have r : RunForm n [(1,n-9-2*t),(3,1),(2,1)] (1+2*t) :=
    ⟨by simp [RunWords.size];omega,by simp;omega,by simp⟩
  have pos : ∀ {i u : Nat}, At [(1,n-9-2*t),(3,1),(2,1)] i u →
      (u=n-9-2*t ∧ i=0) ∨ (u=1 ∧ (i=n-9-2*t+3 ∨ i=n-9-2*t+6)) := by
    intro i u a
    rw [at_cons (by simp),at_cons (by simp),at_cons (by simp)] at a
    rcases a with a|⟨_,a|⟨_,a|⟨_,a⟩⟩⟩
    · omega
    · omega
    · omega
    exact absurd a at_nil
  apply safe_runs r (by omega) (runsBig r (by simp;omega))
  · intro d k z z' _ _ _ _ _ a b _ _ _ _
    have := pos a;have := pos b;omega
  · intro d k z' _ _ _ _ _ _ a b _ _
    have := pos a;have := pos b;omega
  · intro k _ k5 _ f
    obtain ⟨u,a⟩ := f 1 (by omega)
    have := pos a;omega
  intro _ _ a _ _
  have := pos a;omega
end Opus01

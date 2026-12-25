import PivotClose
import FineRepair

/-! The cycles in the two widest bands, built from the same repaired path as the alphabet theorem and with
its orientation property kept: every spaced word (ones equally spaced, at least two ones, not constant) has both
cyclic neighbours one heavier. `assembleFine`, `closingFine_two`, `closingFine_one` repeat the
proofs in PivotClose with `FineAdj` in place of `OrbAdj`; the new input is that no word used in a
closing link is spaced. -/
namespace Opus02
open DD DD.Blocks BandFlow
open Opus01 (twoRun threeTail twoL threeL twoPer threePer)
variable {n : Nat} {x y w : W} {i j k z : Nat}

theorem notSpacedGap {a g : Nat} (p : Per x n) (x0 : x 0=true) (xa : x a=true) (e : a+g=n)
    (xg : x g=false) : ¬Spaced n x := by
  intro s
  have t := congrFun (s.1 a 0 xa x0) g
  simp only [R] at t
  rw [e,Nat.zero_add,xg] at t
  have := p.atAdd 0
  rw [Nat.add_zero,x0] at this
  rw [this] at t;contradiction

theorem notSpacedPair {a : Nat} (p : Per x n) (hn : 0<n) (xa : x a=true) (xb : x (a+1)=true) :
    ¬Spaced n x := by
  intro s
  have t := s.1 a (a+1) xa xb
  have all : ∀ i, x (a+i)=true := by
    intro i
    induction i with
    | zero => exact xa
    | succ i ih =>
      have := congrFun t i
      simp only [R] at this
      rw [show a+(i+1)=a+1+i by omega,←this];exact ih
  obtain ⟨i,xi⟩ := s.2.2.1
  have per := p.extend (Nat.dvd_mul_right n a)
  have := per.atAdd i
  rw [show n*a+i=a+(n*a-a+i) by have := Nat.le_mul_of_pos_left a hn;omega,all,xi] at this
  contradiction

theorem nsA (n7 : 7≤n) (z2 : 2≤z) (zn : z≤n-3) : ¬Spaced n (pA n z) :=
  notSpacedGap (a:=n-2) (g:=2) (Opus01.pivotA z2 zn (by omega)).2.1 (by unfold pA;letters n)
    (by unfold pA;letters n) (by omega) (by unfold pA;letters n)
theorem nsB (n7 : 7≤n) (z2 : 2≤z) : ¬Spaced n (pB n z) := by
  refine notSpacedGap (a:=n-2) (g:=2) (safeB z2 n7).2.1 ?_ ?_ (by omega) ?_ <;>
    (unfold pB;split <;> letters n)
theorem nsTwo (n7 : 7≤n) : ¬Spaced n (eTwo n) :=
  notSpacedGap (a:=n-1) (g:=1) (Opus01.end_two (by omega)).2.1 (by unfold eTwo;letters n)
    (by unfold eTwo;letters n) (by omega) (by unfold eTwo;letters n)
theorem nsSecond (n7 : 7≤n) : ¬Spaced n (eSecond n) :=
  notSpacedPair (a:=2) (Opus01.end_second (by omega)).2.1 (by omega) (by unfold eSecond;letters n)
    (by unfold eSecond;letters n)
theorem nsTop (n7 : 7≤n) : ¬Spaced n (eTop n) :=
  notSpacedPair (a:=2) (Opus01.end_top (by omega)).2.1 (by omega) (by unfold eTop;letters n)
    (by unfold eTop;letters n)
theorem nsFC (n7 : 7≤n) (odd : n%2=1) : ¬Spaced n (fC n) :=
  notSpacedPair (a:=2) (Opus01.pivotFirst n7 odd).1.2.1 (by omega) (by unfold fC;letters n) (by unfold fC;letters n)
theorem nsFD (n7 : 7≤n) (odd : n%2=1) : ¬Spaced n (fD n) :=
  notSpacedPair (a:=2) (Opus01.pivotFirst n7 odd).2.2.1 (by omega) (by unfold fD;letters n) (by unfold fD;letters n)
theorem nsC (n7 : 7≤n) (z3 : 3≤z) (zn : z≤n-4) : ¬Spaced n (pC n z) :=
  notSpacedGap (a:=n-1) (g:=1) (Opus01.pivotR1 z3 zn n7).2.1 (by unfold pC;letters n)
    (by unfold pC;letters n) (by omega) (by unfold pC;letters n)
theorem nsD (n7 : 7≤n) (z3 : 3≤z) : ¬Spaced n (pD n z) := by
  by_cases c : z≤n-5
  · refine notSpacedGap (a:=n-2) (g:=2) (safeD z3 n7).2.1 ?_ ?_ (by omega) ?_ <;>
      (unfold pD;rw [if_pos c];letters n)
  refine notSpacedGap (a:=n-3) (g:=3) (safeD z3 n7).2.1 ?_ ?_ (by omega) ?_ <;>
    (unfold pD;rw [if_neg c];letters n)
theorem nsOne (n7 : 7≤n) : ¬Spaced n (eOne n) := by
  rintro ⟨_,_,_,d,d0,dn,p⟩
  have t := p.atAdd 0
  rw [show eOne n 0=true by unfold eOne;letters n,
    show eOne n (d+0)=false by unfold eOne;letters n] at t
  contradiction

section final
variable {hn : 0<n} {keep : Word n → Bool} {Q P : List (Word n)}

theorem edgeFine {s t : Nat} (a : Kept keep x) (b : Kept keep y) (e : Edge (R x s) (R y t) n)
    (nx : ¬Spaced n x) (ny : ¬Spaced n y) : FineAdj hn (tag n x) (tag n y) :=
  Steps.taggedFine hn a.per b.per ⟨e,fun g => (nx (g.unrot a.per hn)).elim,
    fun g => (ny (g.unrot b.per hn)).elim⟩

def ClosingFine (hn : 0<n) (r : Nat) (P front back : List (Word n)) (start stop : Word n) : Prop :=
  ∃ l m b c, P=front++(l++m)++back ∧ 3≤(l++m).length ∧ Spans hn r (l++m) ∧
    Pivots (FineAdj hn) start l b stop ∧ Route (FineAdj hn) c m stop ∧ FineAdj hn b c

/-- A Hamilton cycle of the band r in which each spaced word has two heavier neighbours. -/
def FineBand (hn : 0<n) (r : Nat) := ∃ l : List (Word n), 3 ≤ l.length ∧ Spans hn r l ∧
    ∃ a b, Route (FineAdj hn) a l b ∧ FineAdj hn b a

theorem ClosingFine.band {r : Nat} {u v : Word n} {front back : List (Word n)}
    (h : ClosingFine hn r P front back u v) : FineBand hn r := by
  obtain ⟨_,_,_,_,_,sz,span,z,tail,edge⟩ := h
  obtain ⟨w,t,p,_,_,u,v⟩ := (z.closes (fun _ _ => FineAdj.swap) tail edge).cycle (nodup_map span.1)
  have q := p.map (rep hn)
  refine ⟨w,by rwa [p.length_eq],⟨q.nodup_iff.mpr span.1,?_,?_⟩,_,t,u,v⟩
  · exact fun x h => span.2.1 x (p.mem_iff.mp h)
  exact fun x h => q.mem_iff.mpr (span.2.2 x h)

theorem assembleFine {r s e K : Nat} {f : Nat → Nat} {p q : Nat → Word n} {u v : Word n}
    (step : ∀ i u v, At P i u → At P (i+1) v → FineAdj hn u v)
    (S : At P s u) (F : At P e v) (span : Spans hn r (cut P s (e+1)))
    (hp : ∀ i, i≤K → At P (f i) (p i)) (hq : ∀ i, i≤K → At P (f i+1) (q i))
    (dec : ∀ i, i<K → f (i+1)<f i) (low : ∀ i, i≤K → s≤f i)
    (link : ∀ i, i<K → FineAdj hn (p (i+1)) (q i)) (close : FineAdj hn (q K) u)
    (first : FineAdj hn (p 0) v) (room : f 0+1<e) :
    ClosingFine hn r P (cut P 0 s) (cut P (e+1) P.length) u v := by
  have l0 := low 0 (by omega)
  have E := F.lt
  have q0 : e-1<P.length := by omega
  have X : At P (e-1) P[e-1] := ⟨q0,rfl⟩
  have F' : At P (e-1+1) v := by rwa [show e-1+1=e by omega]
  refine ⟨cut P s (e-1+1),cut P e (e+1),P[e-1],v,?_,?_,?_,?_,?_,?_⟩
  · rw [show e-1+1=e by omega,cut_join _ (by omega) (by omega),cut_join _ (by omega) (by omega),
      cut_join _ (by omega) (by omega),cut_all]
  · rw [show e-1+1=e by omega,cut_join _ (by omega) (by omega)]
    simp [cut];omega
  · rwa [show e-1+1=e by omega,cut_join _ (by omega) (by omega)]
  · exact pivotTerm step S hp hq dec low link close K 0 (by omega) v (e-1) _ first (by omega) X
  · rw [F.one];exact .one _
  exact step _ _ _ X F'

theorem closingFine_two (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (F : ∀ i u v, At P i u → At P (i+1) v → FineAdj hn u v)
    (K : ∀ w ∈ need2 n, keep (tag n w)=true) :
    ClosingFine hn 2 P [flat n false,tag n (eOne n)] [tag n (eTop n),flat n true]
      (tag n (eTwo n)) (tag n (eSecond n)) := by
  have G : ∀ w ∈ need2 n, Kept keep w := fun w h => keptSafe (need2_safe n7 w h) (K w h)
  have g1 := G (eOne n) (by simp [need2])
  have g2 := G (eTwo n) (by simp [need2])
  have g3 := G (eSecond n) (by simp [need2])
  have g4 := G (eTop n) (by simp [need2])
  have ga : ∀ i, 2*i+2≤n-3 → Kept keep (pA n (2*i+2)) := fun i l => G _ (by
    simp only [need2,List.mem_append,List.mem_flatMap,List.mem_range]
    exact Or.inr ⟨i,by omega,by simp⟩)
  have gb : ∀ i, 2*i+2≤n-3 → Kept keep (pB n (2*i+2)) := fun i l => G _ (by
    simp only [need2,List.mem_append,List.mem_flatMap,List.mem_range]
    exact Or.inr ⟨i,by omega,by simp⟩)
  have step := pathStep R
  have S := spansP R
  obtain ⟨i,I1,I2⟩ := g1.next g2 R (nextOne (by omega))
  obtain ⟨j,J3,J4⟩ := g3.next g4 R (nextTop (by omega) odd)
  have pos : ∀ i, ∃ t, 2*i+2≤n-3 → At P t (tag n (pA n (2*i+2))) ∧ At P (t+1) (tag n (pB n (2*i+2))) := by
    intro i
    by_cases l : 2*i+2≤n-3
    · obtain ⟨t,h⟩ := (ga i l).next (gb i l) R (nextA n7 odd (by omega) (by omega) l)
      exact ⟨t,fun _ => h⟩
    exact ⟨0,fun h => absurd h l⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pos
  have low : ∀ k, 2*k+2≤n-3 → i+1<f k := fun k l =>
    g2.before (ga k l) R (belowTwo n7 l) I2 (hf k l).1
  have room : f 0+1<j := (gb 0 (by omega)).before g3 R (endB n7) (hf 0 (by omega)).2 J3
  have l0 := low 0 (by omega)
  have len := J4.lt
  obtain ⟨z,i1,o,j2⟩ := terminals S step I1 (by rw [tagOne (by omega)]) J4 (tagTop hn (by omega))
    (by omega) (by omega)
  subst i1
  have span := bandTwo (by omega) S z I1 (by rw [tagOne (by omega)])
    (by rwa [show P.length-2=j+1 by omega]) (tagTop hn (by omega)) o (by omega)
  rw [show P.length-2=j+1 by omega] at span
  have front : cut P 0 2=[flat n false,tag n (eOne n)] := by
    rw [←cut_join P (show 0≤1 by omega) (show 1≤2 by omega),z.one,I1.one];rfl
  have back : cut P (j+1) P.length=[tag n (eTop n),flat n true] := by
    have o' := o.one
    rw [show P.length-1=j+1+1 by omega] at o'
    rw [←cut_join P (show j+1≤j+1+1 by omega) (show j+1+1≤P.length by omega),J4.one,
      show P.length=j+1+1+1 by omega,o'];rfl
  rw [←front,←back]
  refine assembleFine (K:=(n-5)/2) (f:=f) (p:=fun i => tag n (pA n (2*i+2)))
    (q:=fun i => tag n (pB n (2*i+2))) F I2 J3 span (fun i l => (hf i (by omega)).1)
    (fun i l => (hf i (by omega)).2) ?_ (fun k l => by have := low k (by omega);omega) ?_ ?_ ?_ room
  · intro k l
    exact (ga (k+1) (by omega)).before (ga k (by omega)) R
      (downA n7 (by omega) (by omega)) (hf (k+1) (by omega)).1 (hf k (by omega)).1
  · intro k l
    exact FineAdj.swap (edgeFine (gb k (by omega)) (ga (k+1) (by omega)) (linkA n7 (by omega) (by omega))
      (nsB n7 (by omega)) (nsA n7 (by omega) (by omega)))
  · have e : 2*((n-5)/2)+2=n-3 := by omega
    have := gb ((n-5)/2) (by omega)
    simp only [e] at this ⊢
    exact edgeFine this g2 (linkLastA n7) (nsB n7 (by omega)) (nsTwo n7)
  exact FineAdj.swap (edgeFine g3 (ga 0 (by omega)) (linkEndA n7) (nsSecond n7) (nsA n7 (by omega) (by omega)))

theorem closingFine_one (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (F : ∀ i u v, At P i u → At P (i+1) v → FineAdj hn u v)
    (K : ∀ w ∈ need1 n, keep (tag n w)=true) :
    ClosingFine hn 1 P [flat n false] [flat n true] (tag n (eOne n)) (tag n (eTop n)) := by
  have G : ∀ w ∈ need1 n, Kept keep w := fun w h => keptSafe (need1_safe n7 odd w h) (K w h)
  have g1 := G (eOne n) (by simp [need1])
  have g4 := G (eTop n) (by simp [need1])
  have ga : ∀ i, 2*i+1≤n-4 → Kept keep (oneP n i) := fun i l => G _ (by
    simp only [need1,List.mem_append,List.mem_flatMap,List.mem_range]
    exact Or.inr ⟨i,by omega,by simp⟩)
  have gb : ∀ i, 2*i+1≤n-4 → Kept keep (oneQ n i) := fun i l => G _ (by
    simp only [need1,List.mem_append,List.mem_flatMap,List.mem_range]
    exact Or.inr ⟨i,by omega,by simp⟩)
  have step := pathStep R
  have S := spansP R
  obtain ⟨i,I1⟩ := g1.pos R
  obtain ⟨j,J4⟩ := g4.pos R
  have pos : ∀ i, ∃ t, 2*i+1≤n-4 → At P t (tag n (oneP n i)) ∧ At P (t+1) (tag n (oneQ n i)) := by
    intro i
    by_cases l : 2*i+1≤n-4
    · obtain ⟨t,h⟩ := (ga i l).next (gb i l) R (nextOneP n7 odd i l)
      exact ⟨t,fun _ => h⟩
    exact ⟨0,fun h => absurd h l⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pos
  have low : ∀ k, 2*k+1≤n-4 → i<f k := fun k l =>
    g1.before (ga k l) R (belowOneP n7 k l) I1 (hf k l).1
  have room : f 0+1<j := (gb 0 (by omega)).before g4 R (endD n7 odd) (hf 0 (by omega)).2 J4
  have l0 := low 0 (by omega)
  have len := J4.lt
  have down : ∀ k, 2*k+3≤n-4 → f (k+1)<f k := by
    intro k l
    refine (ga (k+1) (by omega)).before (ga k (by omega)) R ?_ (hf (k+1) (by omega)).1 (hf k (by omega)).1
    cases k with
    | zero => exact downFirst n7
    | succ k => rw [oneP_succ,oneP_succ];exact downC n7 (by omega) (by omega)
  have long : 5≤P.length := by
    have a : f 1<f 0 := down 0 (by omega)
    have b : i<f 1 := low 1 (by omega)
    omega
  obtain ⟨z,i1,o,j2⟩ := terminals S step I1 (by rw [tagOne (by omega)]) J4 (tagTop hn (by omega))
    (by omega) long
  subst i1
  have span := bandOne (by omega) S z o long
  rw [show P.length-1=j+1 by omega] at span
  have back : cut P (j+1) P.length=[flat n true] := by
    have o' := o.one
    rwa [show P.length-1=j+1 by omega,show j+1+1=P.length by omega] at o'
  rw [←z.one,←back]
  refine assembleFine (K:=(n-5)/2) (f:=f) (p:=fun i => tag n (oneP n i))
    (q:=fun i => tag n (oneQ n i)) F I1 J4 span (fun i l => (hf i (by omega)).1)
    (fun i l => (hf i (by omega)).2) (fun k l => down k (by omega))
    (fun k l => by have := low k (by omega);omega) ?_ ?_ ?_ room
  · intro k l
    apply FineAdj.swap
    have a := gb k (by omega)
    have b := ga (k+1) (by omega)
    cases k with
    | zero => exact edgeFine a b (linkFirstC n7) (nsFD n7 odd) (nsC n7 (by omega) (by omega))
    | succ k =>
      change FineAdj hn (tag n (oneQ n (k+1))) (tag n (oneP n (k+1+1)))
      rw [oneQ_succ] at a ⊢
      rw [oneP_succ] at b ⊢
      exact edgeFine a b (linkC n7 (by omega) (by omega))
        (nsD n7 (by omega)) (nsC n7 (by omega) (by omega))
  · have a := gb ((n-5)/2) (by omega)
    obtain ⟨t,e⟩ : ∃ t, (n-5)/2=t+1 := ⟨(n-7)/2,by omega⟩
    change FineAdj hn (tag n (oneQ n ((n-5)/2))) _
    rw [e,oneQ_succ,show 2*t+3=n-4 by omega] at a ⊢
    exact edgeFine a g1 (linkLastC n7) (nsD n7 (by omega)) (nsOne n7)
  exact FineAdj.swap (edgeFine g4 (ga 0 (by omega)) (linkEndC n7) (nsTop n7) (nsFC n7 odd))


/-- One repaired path, protected and fine at once. -/
theorem fineBase (hn : 0<n) (odd : n%2=1) : ∃ Q P, Dispatch.Protected hn (DD.Blocks.keep (n:=n) []) Q P ∧
    ∀ i u v, At P i u → At P (i+1) v → FineAdj hn u v := by
  obtain ⟨Q,P,a,b,O,S,p,r,k⟩ := Steps.repairedSafe hn odd
  have w : ∀ i u v, At P i u → At P (i+1) v → FineAdj hn u v := by
    intro i u v x y
    obtain ⟨c,d,e⟩ := x.next y
    exact (r.walk _ _ _ _ e).fine odd
  refine ⟨Q,P,⟨O,S,p,?_,k⟩,w⟩
  have ne : P≠[] := by obtain ⟨t,e⟩ := r.cons;rw [e];simp
  apply routeOfWalk ne
  intro u v s t e
  obtain ⟨i,j,f⟩ := (r.walk _ _ _ _ e).fine odd
  exact ⟨i,j,f.1⟩

/-- **The two widest bands with the orientation property**, every odd n≥7. -/
theorem fineBands (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) : FineBand hn 1 ∧ FineBand hn 2 := by
  obtain ⟨Q,P,R,F⟩ := fineBase hn odd
  exact ⟨(closingFine_one n7 odd R F (fun w h => keepSafe (need1_safe n7 odd w h))).band,
    (closingFine_two n7 odd R F (fun w h => keepSafe (need2_safe n7 w h))).band⟩
end final
end Opus02
#print axioms Opus02.fineBands

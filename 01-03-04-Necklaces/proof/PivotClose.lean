import ZoneFacts
import Narrow
import Ladder
/-! Job 02. Closing the two widest bands from pivots of the reverse Gray order.
Words `w : W` are canonical (`Big`) streams, index 0 first; the listed word is `tag n w`.
`Q` is the ordered list before surgery and `P` the repaired path of one and the same
`Dispatch.Protected hn keep Q P`. -/
namespace Opus02
open DD DD.Blocks BandFlow
open Opus01 (twoRun threeTail twoL threeL twoPer threePer)
variable {n : Nat} {x y w : W} {i j k z : Nat}

/-! ## Successors in the full ordered list -/
/-- Adjacent integer ranks: nothing canonical, or even periodic, fits between. -/
theorem nextOfRank (hn : 0<n) (px : Per x n) (py : Per y n) (bx : Big x) (by' : Big y)
    (e : value x n=value y n+1) : OriginalNext n x y := by
  refine ⟨hn,px,py,bx,by',(rank_lt py px hn).mp (by omega),?_⟩
  intro z pz _ u v
  have a := (rank_lt py pz hn).mpr u
  have b := (rank_lt pz px hn).mpr v
  omega

/-- Common tail 10 after a differing letter: the ranks end in 100 and 011. -/
theorem tailRank {t : Nat} (pre : EqP x y t) (ox : P x (t+1)=true) (oy : P y (t+1)=false)
    (x1 : x (t+1)=true) (y1 : y (t+1)=true) (x2 : x (t+2)=false) (y2 : y (t+2)=false) :
    value x (t+3)=value y (t+3)+1 := by
  have v := pre.value_eq
  have a : P x (t+2)=false := by rw [P,ox,x1];rfl
  have b : P y (t+2)=true := by rw [P,oy,y1];rfl
  have c : P x (t+3)=false := by rw [P,a,x2];rfl
  have d : P y (t+3)=true := by rw [P,b,y2];rfl
  simp only [value,ox,oy,a,b,c,d,v]
  simp
  omega

theorem parZero (i : Nat) : ∀ k, (∀ j, i≤j → j<i+k → w j=false) → P w (i+k)=P w i := by
  intro k
  induction k with
  | zero => intro _;rfl
  | succ k ih =>
    intro f
    rw [←Nat.add_assoc,P,ih (fun j a b => f j a (by omega)),f (i+k) (by omega) (by omega)]
    simp

theorem parOne (i : Nat) : ∀ k, (∀ j, i≤j → j<i+k → w j=true) →
    P w (i+k)=(P w i ^^ decide (k%2=1)) := by
  intro k
  induction k with
  | zero => intro _;simp
  | succ k ih =>
    intro f
    rw [←Nat.add_assoc,P,ih (fun j a b => f j a (by omega)),f (i+k) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with c|c
    · simp [c,show (k+1)%2=1 by omega]
    simp [c,show (k+1)%2=0 by omega]

/-- parity after `1 0^a 1^b` -/
theorem parTwo {a b : Nat} (w0 : w 0=true) (f : ∀ j, 0<j → j<1+a → w j=false)
    (g : ∀ j, 1+a≤j → j<1+a+b → w j=true) : P w (1+a+b)=decide (b%2=0) := by
  rw [parOne (1+a) b g,parZero 1 a (fun j u v => f j (by omega) v)]
  rcases Nat.mod_two_eq_zero_or_one b with c|c <;> simp [P,w0,c]

theorem two_at {a b c e : Nat} (len : n=1+a+b+c+e) (l : i<n) :
    twoRun a b c e i=decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ a+b+c<i) := twoL (by omega)
theorem three_at {a b f : Nat} (len : n=a+b+f+3) (l : i<n) :
    threeTail a b f i=decide (i=0 ∨ (a<i ∧ i≤a+b) ∨ (a+b+1<i ∧ i≤a+b+1+f)) := threeL (by omega)

/-! ### the words -/
/-- `1 0^{n-1}`, `1 0^{n-2} 1`, `1 0 1^{n-3} 0`, `1 0 1^{n-2}` -/
def eOne (n : Nat) : W := twoRun (n-1) 0 0 0
def eTwo (n : Nat) : W := twoRun (n-2) 1 0 0
def eSecond (n : Nat) : W := twoRun 1 (n-3) 1 0
def eTop (n : Nat) : W := twoRun 1 (n-2) 0 0
/-- r=2: `1 0^z 1^{n-z-2} 0` -/
def pA (n z : Nat) : W := twoRun z (n-z-2) 1 0
/-- r=2: `1 0^z 1^{n-z-4} 0 1 0` for z≤n-5, and `1 0^{n-4} 1 1 0` for z=n-3 -/
def pB (n z : Nat) : W := if z≤n-5 then threeTail z (n-z-4) 1 else twoRun (n-4) 2 1 0
/-- r=1: `1 0 1^{n-5} 0 1 1` and `1 0 1^{n-5} 0 1 0` -/
def fC (n : Nat) : W := twoRun 1 (n-5) 1 2
def fD (n : Nat) : W := threeTail 1 (n-5) 1
/-- r=1: `1 0^z 1 0 1^{n-z-3}` -/
def pC (n z : Nat) : W := twoRun z 1 1 (n-z-3)
/-- r=1: `1 0^z 1 0 1^{n-z-4} 0` for z≤n-5, and `1 0^{n-4} 1 0 0` for z=n-4 -/
def pD (n z : Nat) : W := if z≤n-5 then threeTail z 1 (n-z-4) else twoRun (n-4) 1 2 0

theorem safeB (z2 : 2≤z) (hn : 7≤n) : Safe n (pB n z) := by
  unfold pB;split
  · exact Opus01.pivotB z2 (by omega) hn
  exact Opus01.pivotB_last hn
theorem safeD (z3 : 3≤z) (hn : 7≤n) : Safe n (pD n z) := by
  unfold pD;split
  · exact Opus01.pivotR1_next z3 (by omega) hn
  exact Opus01.pivotR1_last hn

attribute [local irreducible] twoRun threeTail

/-- evaluate one letter of a named word; the argument is the length -/
macro "letters" n:ident : tactic => `(tactic| (
  first
  | exact (two_at (n:=$n) (by omega) (by omega)).trans (decide_eq_true (by omega))
  | exact (two_at (n:=$n) (by omega) (by omega)).trans (decide_eq_false (by omega))
  | exact (three_at (n:=$n) (by omega) (by omega)).trans (decide_eq_true (by omega))
  | exact (three_at (n:=$n) (by omega) (by omega)).trans (decide_eq_false (by omega))))

/-- **r=2 successor.** `B_z` immediately follows `A_z` in the full ordered list. -/
theorem nextA (hn : 7≤n) (odd : n%2=1) (z2 : 2≤z) (ev : z%2=0) (zn : z≤n-3) :
    OriginalNext n (pA n z) (pB n z) := by
  have sa : Safe n (pA n z) := Opus01.pivotA z2 zn (by omega)
  have sb : Safe n (pB n z) := safeB z2 hn
  apply nextOfRank (by omega) sa.2.1 sb.2.1 sa.1 sb.1
  obtain ⟨t,hN⟩ : ∃ t, t+3=n := ⟨n-3,by omega⟩
  suffices H : value (pA n z) (t+3)=value (pB n z) (t+3)+1 by rwa [hN] at H
  by_cases c : z≤n-5
  · have pa : P (pA n z) (t+1)=true := by
      rw [show t+1=1+z+(n-z-3) by omega]
      rw [parTwo (by unfold pA;letters n) (by intro j _ _;unfold pA;letters n) (by intro j _ _;unfold pA;letters n)]
      exact decide_eq_true (by omega)
    have pb : P (pB n z) (t+1)=false := by
      unfold pB;rw [if_pos c]
      rw [show t+1=1+z+(n-z-4)+1 by omega,P]
      rw [parTwo (by letters n) (by intro j _ _;letters n) (by intro j _ _;letters n)]
      rw [show threeTail z (n-z-4) 1 (1+z+(n-z-4))=false by letters n]
      rw [decide_eq_false (by omega)];rfl
    apply tailRank _ pa pb
    · unfold pA;letters n
    · unfold pB;rw [if_pos c];letters n
    · unfold pA;letters n
    · unfold pB;rw [if_pos c];letters n
    intro j l
    unfold pA pB;rw [if_pos c,two_at (n:=n) (by omega) (by omega),three_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have pa : P (pA n z) (t+1)=true := by
    rw [show t+1=1+z+0 by omega]
    rw [parTwo (by unfold pA;letters n) (by intro j _ _;unfold pA;letters n) (by intro j _ _;omega)]
    rfl
  have pb : P (pB n z) (t+1)=false := by
    unfold pB;rw [if_neg c]
    rw [show t+1=1+(n-4)+1 by omega]
    rw [parTwo (by letters n) (by intro j _ _;letters n) (by intro j _ _;letters n)]
    rfl
  apply tailRank _ pa pb
  · unfold pA;letters n
  · unfold pB;rw [if_neg c];letters n
  · unfold pA;letters n
  · unfold pB;rw [if_neg c];letters n
  intro j l
  unfold pA pB;rw [if_neg c,two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

/-- last-letter form -/
theorem nextLast (sx : Safe n x) (sy : Safe n y) (hn : 0<n) (pre : EqP x y (n-1))
    (o : P x n=true) (e : y (n-1)≠x (n-1)) : OriginalNext n x y := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  apply rawNext sx.2.1 sy.2.1 sx.1 sy.1 pre o
  rw [P] at o ⊢
  rw [←EqP.par (show EqP x y t from pre)]
  simp only [Nat.add_sub_cancel] at e
  revert o e
  cases P x t <;> cases x t <;> cases y t <;> decide

theorem nextOne (hn : 5≤n) : OriginalNext n (eOne n) (eTwo n) := by
  apply nextLast (Opus01.end_one hn) (Opus01.end_two hn) (by omega)
  · intro j l;rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · have := parTwo (w:=eOne n) (a:=n-1) (b:=0) (by unfold eOne;letters n)
      (by intro j _ _;unfold eOne;letters n) (by intro j _ _;omega)
    rw [show 1+(n-1)+0=n by omega] at this;exact this
  change eTwo n (n-1)≠eOne n (n-1)
  rw [show eTwo n (n-1)=true by unfold eTwo;letters n,show eOne n (n-1)=false by unfold eOne;letters n]
  decide

theorem nextTop (hn : 5≤n) (odd : n%2=1) : OriginalNext n (eSecond n) (eTop n) := by
  apply nextLast (Opus01.end_second hn) (Opus01.end_top hn) (by omega)
  · intro j l;rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · have := parTwo (w:=eSecond n) (a:=1) (b:=n-3) (by unfold eSecond;letters n)
      (by intro j _ _;unfold eSecond;letters n) (by intro j _ _;unfold eSecond;letters n)
    have g : ∀ m, m=1+1+(n-3)+1 →
        P (eSecond n) m=(P (eSecond n) (1+1+(n-3)) ^^ eSecond n (1+1+(n-3))) := by rintro _ rfl;rfl
    change P (eSecond n) n=true
    rw [g n (by omega),this,show eSecond n (1+1+(n-3))=false by unfold eSecond;letters n,
      decide_eq_true (by omega)];rfl
  change eTop n (n-1)≠eSecond n (n-1)
  rw [show eTop n (n-1)=true by unfold eTop;letters n,show eSecond n (n-1)=false by unfold eSecond;letters n]
  decide

/-- parity after `1 0^a 1^b 0 1^e` -/
theorem parThree {a b e : Nat} (w0 : w 0=true) (f : ∀ j, 0<j → j<1+a → w j=false)
    (g : ∀ j, 1+a≤j → j<1+a+b → w j=true) (h : w (1+a+b)=false)
    (l : ∀ j, 1+a+b+1≤j → j<1+a+b+1+e → w j=true) :
    P w (1+a+b+1+e)=decide ((b+e)%2=0) := by
  rw [parOne _ e l,P,parTwo w0 f g,h]
  rcases Nat.mod_two_eq_zero_or_one b with c|c <;> rcases Nat.mod_two_eq_zero_or_one e with d|d <;>
    simp [Nat.add_mod,c,d]

/-- r=1, first pivot -/
theorem nextFirst (hn : 7≤n) (odd : n%2=1) : OriginalNext n (fC n) (fD n) := by
  obtain ⟨sc,sd⟩ := Opus01.pivotFirst hn odd
  apply nextLast sc sd (by omega)
  · intro j l;rw [two_at (n:=n) (by omega) (by omega),three_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · have := parThree (w:=twoRun 1 (n-5) 1 2) (a:=1) (b:=n-5) (e:=2) (by letters n)
      (by intro j _ _;letters n) (by intro j _ _;letters n) (by letters n) (by intro j _ _;letters n)
    rw [show 1+1+(n-5)+1+2=n by omega] at this
    rw [this];exact decide_eq_true (by omega)
  change fD n (n-1)≠twoRun 1 (n-5) 1 2 (n-1)
  rw [show fD n (n-1)=false by unfold fD;letters n,show twoRun 1 (n-5) 1 2 (n-1)=true by letters n]
  decide

/-- **r=1 successor** -/
theorem nextC (hn : 7≤n) (odd : n%2=1) (z3 : 3≤z) (oz : z%2=1) (zn : z≤n-4) :
    OriginalNext n (pC n z) (pD n z) := by
  apply nextLast (Opus01.pivotR1 z3 zn hn) (safeD z3 hn) (by omega)
  · intro j l
    unfold pD;split
    · rw [two_at (n:=n) (by omega) (by omega),three_at (n:=n) (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · have := parThree (w:=twoRun z 1 1 (n-z-3)) (a:=z) (b:=1) (e:=n-z-3) (by letters n)
      (by intro j _ _;letters n) (by intro j _ _;letters n) (by letters n) (by intro j _ _;letters n)
    rw [show 1+z+1+1+(n-z-3)=n by omega] at this
    rw [this];exact decide_eq_true (by omega)
  rw [show twoRun z 1 1 (n-z-3) (n-1)=true by letters n,show pD n z (n-1)=false by unfold pD;split <;> letters n]
  decide

/-! ## Reversed pivot order: later pivots are earlier in the list -/
theorem ahead (t : Nat) (pre : EqP x y t) (ne : x t≠y t) (e : P x (t+1)=false) : x ≺ y :=
  ⟨t,pre,ne,e⟩

theorem downA (hn : 7≤n) (z2 : 2≤z) (zn : z+2≤n-3) : pA n z ≺ pA n (z+2) := by
  refine ahead (z+1) ?_ ?_ ?_
  · intro j l;unfold pA
    rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show pA n z (z+1)=true by unfold pA;letters n,show pA n (z+2) (z+1)=false by unfold pA;letters n]
    decide
  rw [show z+1+1=1+z+1 by omega,parTwo (by unfold pA;letters n) (by intro j _ _;unfold pA;letters n)
    (by intro j _ _;unfold pA;letters n)];rfl

theorem downC (hn : 7≤n) (z3 : 3≤z) (zn : z+2≤n-4) : pC n z ≺ pC n (z+2) := by
  refine ahead (z+1) ?_ ?_ ?_
  · intro j l;unfold pC
    rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show pC n z (z+1)=true by unfold pC;letters n,show pC n (z+2) (z+1)=false by unfold pC;letters n]
    decide
  rw [show z+1+1=1+z+1 by omega,parTwo (by unfold pC;letters n) (by intro j _ _;unfold pC;letters n)
    (by intro j _ _;unfold pC;letters n)];rfl

theorem downFirst (hn : 7≤n) : fC n ≺ pC n 3 := by
  refine ahead 2 ?_ ?_ ?_
  · intro j l;unfold fC pC
    rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show fC n 2=true by unfold fC;letters n,show pC n 3 2=false by unfold pC;letters n];decide
  rw [show 2+1=1+1+1 by omega,parTwo (by unfold fC;letters n) (by intro j _ _;unfold fC;letters n)
    (by intro j _ _;unfold fC;letters n)];rfl

/-- every pivot comes after `eOne`, hence (being different from it) from `eTwo` on -/
theorem belowOne (b0 : y 0=true) (t : Nat) (t0 : 0<t) (tn : t<n) (hz : ∀ j, 0<j → j<t → y j=false)
    (ht : y t=true) : y ≺ eOne n := by
  refine ahead t ?_ ?_ ?_
  · intro j l;unfold eOne
    rw [two_at (n:=n) (by omega) (by omega)]
    by_cases c : j=0
    · subst c;rw [b0];rfl
    rw [hz j (by omega) l];exact (decide_eq_false (by omega)).symm
  · rw [ht,show eOne n t=false by unfold eOne;letters n];decide
  have := parTwo (w:=y) (a:=t-1) (b:=1) b0 (fun j a b => hz j a (by omega))
    (fun j a b => by rw [show j=t by omega];exact ht)
  rw [show t+1=1+(t-1)+1 by omega,this];rfl

theorem belowTwo (hn : 7≤n) (zn : z≤n-3) : pA n z ≺ eTwo n := by
  refine ahead (z+1) ?_ ?_ ?_
  · intro j l;unfold pA eTwo
    rw [two_at (n:=n) (by omega) (by omega),two_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show pA n z (z+1)=true by unfold pA;letters n,show eTwo n (z+1)=false by unfold eTwo;letters n]
    decide
  rw [show z+1+1=1+z+1 by omega,parTwo (by unfold pA;letters n) (by intro j _ _;unfold pA;letters n)
    (by intro j _ _;unfold pA;letters n)];rfl

theorem endB (hn : 7≤n) : eSecond n ≺ pB n 2 := by
  have c : 2≤n-5 := by omega
  refine ahead 2 ?_ ?_ ?_
  · intro j l;unfold eSecond pB;rw [if_pos c]
    rw [two_at (n:=n) (by omega) (by omega),three_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show eSecond n 2=true by unfold eSecond;letters n,
      show pB n 2 2=false by unfold pB;rw [if_pos c];letters n];decide
  rw [show 2+1=1+1+1 by omega,parTwo (by unfold eSecond;letters n) (by intro j _ _;unfold eSecond;letters n)
    (by intro j _ _;unfold eSecond;letters n)];rfl

theorem endD (hn : 7≤n) (odd : n%2=1) : eTop n ≺ fD n := by
  refine ahead (n-3) ?_ ?_ ?_
  · intro j l;unfold eTop fD
    rw [two_at (n:=n) (by omega) (by omega),three_at (n:=n) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [show eTop n (n-3)=true by unfold eTop;letters n,show fD n (n-3)=false by unfold fD;letters n];decide
  rw [show n-3+1=1+1+(n-4) by omega,parTwo (by unfold eTop;letters n) (by intro j _ _;unfold eTop;letters n)
    (by intro j _ _;unfold eTop;letters n)];exact decide_eq_false (by omega)

/-! ## Closing adjacencies, up to rotation -/
/-- letters n of a rotated word, reduced to one period -/
theorem rotLetter (p : Per x n) (s j : Nat) : R x s j=if s+j<n then x (s+j) else x (s+j-n) := by
  split
  · rfl
  have := p.atAdd (s+j-n)
  rw [←this,R];congr 1;omega

theorem oneFlip (s t : Nat) (tn : t<n) (p : Per x n) (ne : (if s+t<n then x (s+t) else x (s+t-n))≠y t)
    (f : ∀ j, j<n → j≠t → (if s+j<n then x (s+j) else x (s+j-n))=y j) :
    Edge (R x s) (R y 0) n := by
  refine ⟨t,tn,?_,?_⟩
  · rw [rotLetter p,r0];exact ne
  intro j l e
  rw [rotLetter p,r0];exact f j l e

macro "word_eq" n:ident : tactic => `(tactic| (
  first
  | exact (two_at (n:=$n) (by omega) (by omega)).trans ((decide_eq_decide.mpr (by omega)).trans (two_at (n:=$n) (by omega) (by omega)).symm)
  | exact (three_at (n:=$n) (by omega) (by omega)).trans ((decide_eq_decide.mpr (by omega)).trans (two_at (n:=$n) (by omega) (by omega)).symm)))
macro "word_ne" n:ident : tactic => `(tactic| (
  intro h
  first
  | (have h := decide_eq_decide.mp ((two_at (n:=$n) (by omega) (by omega)).symm.trans (h.trans (two_at (n:=$n) (by omega) (by omega))));omega)
  | (have h := decide_eq_decide.mp ((three_at (n:=$n) (by omega) (by omega)).symm.trans (h.trans (two_at (n:=$n) (by omega) (by omega))));omega)))

/-- `B_z` to `A_{z+2}` -/
theorem linkA (hn : 7≤n) (z2 : 2≤z) (zn : z≤n-5) : Edge (R (pB n z) (n-2)) (R (pA n (z+2)) 0) n := by
  have p := (safeB (n:=n) z2 hn).2.1
  refine oneFlip (n-2) 2 (by omega) p ?_ ?_
  · unfold pB pA;rw [if_pos zn,if_neg (by omega)];word_ne n
  intro j l e
  unfold pB pA;rw [if_pos zn];split <;> word_eq n
/-- `B_{n-3}` to `0^{n-2}11` -/
theorem linkLastA (hn : 7≤n) : Edge (R (pB n (n-3)) (n-2)) (R (eTwo n) 0) n := by
  have p := (safeB (n:=n) (z:=n-3) (by omega) hn).2.1
  refine oneFlip (n-2) 2 (by omega) p ?_ ?_
  · unfold pB eTwo;rw [if_neg (show ¬(n-3≤n-5) by omega),if_neg (by omega)];word_ne n
  intro j l e
  unfold pB eTwo;rw [if_neg (show ¬(n-3≤n-5) by omega)];split <;> word_eq n
/-- `01^{n-3}01` to `A_2` -/
theorem linkEndA (hn : 7≤n) : Edge (R (eSecond n) 0) (R (pA n 2) 0) n := by
  have p := (Opus01.end_second (n:=n) (by omega)).2.1
  refine oneFlip 0 2 (by omega) p ?_ ?_
  · unfold eSecond pA;rw [if_pos (by omega)];word_ne n
  intro j l e
  unfold eSecond pA;rw [if_pos (by omega)];word_eq n

theorem linkC (hn : 7≤n) (z3 : 3≤z) (zn : z+2≤n-4) : Edge (R (pD n z) (n-2)) (R (pC n (z+2)) 0) n := by
  have p := (safeD (n:=n) z3 hn).2.1
  refine oneFlip (n-2) 2 (by omega) p ?_ ?_
  · unfold pD pC;rw [if_pos (show z≤n-5 by omega),if_neg (by omega)];word_ne n
  intro j l e
  unfold pD pC;rw [if_pos (show z≤n-5 by omega)];split <;> word_eq n
theorem linkLastC (hn : 7≤n) : Edge (R (pD n (n-4)) (n-3)) (R (eOne n) 0) n := by
  have p := (safeD (n:=n) (z:=n-4) (by omega) hn).2.1
  refine oneFlip (n-3) 3 (by omega) p ?_ ?_
  · unfold pD eOne;rw [if_neg (show ¬(n-4≤n-5) by omega),if_neg (by omega)];word_ne n
  intro j l e
  unfold pD eOne;rw [if_neg (show ¬(n-4≤n-5) by omega)];split <;> word_eq n
theorem linkFirstC (hn : 7≤n) : Edge (R (fD n) (n-4)) (R (pC n 3) 0) n := by
  have p : Per (fD n) n := by have := threePer (a:=1) (b:=n-5) (f:=1);rwa [show 1+(n-5)+1+3=n by omega] at this
  refine oneFlip (n-4) 2 (by omega) p ?_ ?_
  · unfold fD pC;rw [if_pos (by omega)];word_ne n
  intro j l e
  unfold fD pC;split <;> word_eq n
theorem linkEndC (hn : 7≤n) : Edge (R (eTop n) 0) (R (fC n) 0) n := by
  have p := (Opus01.end_top (n:=n) (by omega)).2.1
  refine oneFlip 0 (n-3) (by omega) p ?_ ?_
  · unfold eTop fC;rw [if_pos (by omega)];word_ne n
  intro j l e
  unfold eTop fC;rw [if_pos (by omega)];word_eq n

/-! ## Positions in one repaired path -/
section positions
variable {hn : 0<n} {keep : Word n → Bool} {Q P : List (Word n)}

/-- What a protected word needs: canonical, periodic, starting with 1, and kept. -/
structure Kept (keep : Word n → Bool) (w : W) : Prop where
  big : Big w
  per : Per w n
  one : w 0=true
  on : keep (tag n w)=true

theorem keptSafe (s : Safe n w) (k : keep (tag n w)=true) : Kept keep w :=
  ⟨s.1,s.2.1,s.1.head s.2.2.1,k⟩

theorem Kept.memQ (g : Kept keep w) (O : Ordered hn Q) : tag n w ∈ Q := by
  apply (O.1 _).mpr
  rw [tagStream hn g.per]
  obtain ⟨b,p,o,_⟩ := g
  clear O
  cases n with
  | zero => omega
  | succ k => exact b.bottom p ⟨0,o⟩

theorem spansP (R : Dispatch.Protected hn keep Q P) : Spans hn 0 P := by
  have p := R.perm.map (rep hn)
  exact ⟨p.nodup_iff.mpr R.spans.1,fun a h => R.spans.2.1 a (R.perm.mem_iff.mp h),
    fun a h => p.mem_iff.mpr (R.spans.2.2 a h)⟩

theorem Kept.pos (g : Kept keep w) (R : Dispatch.Protected hn keep Q P) : ∃ i, At P i (tag n w) :=
  List.mem_iff_getElem.mp (R.perm.mem_iff.mpr (g.memQ R.order))

/-- Reverse Gray order gives increasing positions in the repaired path. -/
theorem Kept.before (a : Kept keep x) (b : Kept keep y) (R : Dispatch.Protected hn keep Q P)
    (lt : y ≺ x) (A : At P i (tag n x)) (B : At P j (tag n y)) : i<j := by
  have d := tagRank hn a.per b.per a.one b.one lt
  apply Nat.lt_of_not_ge
  intro bad
  rcases Nat.eq_or_lt_of_le bad with eq|rev
  · subst j
    rw [A.uniq B] at d
    exact Nat.lt_irrefl _ d
  have F := R.order.2.filter keep
  rw [R.stable.1] at F
  exact Nat.lt_asymm d (markedPair (R:=fun a b => rank hn a < rank hn b) F B A b.on a.on rev)

/-- An immediate successor in `Q` between protected words is still the next vertex of `P`. -/
theorem Kept.next (a : Kept keep x) (b : Kept keep y) (R : Dispatch.Protected hn keep Q P)
    (step : OriginalNext n x y) : ∃ i, At P i (tag n x) ∧ At P (i+1) (tag n y) :=
  positions (survives R.order step ⟨0,b.one⟩ R.stable a.on b.on)

theorem repPos (S : (P.map (rep hn)).Nodup) {u v : Word n} (a : At P i u) (b : At P j v)
    (e : rep hn u=rep hn v) : i=j := by
  have a' : At (P.map (rep hn)) i (rep hn u) := ⟨by simpa using a.lt,by rw [List.getElem_map,a.choose_spec]⟩
  have b' : At (P.map (rep hn)) j (rep hn u) := ⟨by simpa using b.lt,by rw [List.getElem_map,b.choose_spec,e]⟩
  exact a'.posEq b' S
end positions

/-! ## The two lightest and two heaviest orbits -/
section light
variable {hn : 0<n}
def flat (n : Nat) (b : Bool) : Word n := fun _ => b
/-- the constant word with its last letter changed: `0^{n-1}1` or `1^{n-1}0` -/
def dent (n : Nat) (b : Bool) : Word n := fun i => if i.val+1=n then !b else b

theorem dentRep (hn : 0<n) (b : Bool) (i : Fin n) :
    rep hn (changeBit (flat n b) i)=rep hn (dent n b) := by
  rw [←rep_rot (hn:=hn) (a:=changeBit (flat n b) i) (i.val+1)]
  congr 1
  funext j
  have li := i.isLt
  have lj := j.isLt
  have e : ((i.val+1+j.val)%n=i.val) ↔ j.val+1=n := by
    by_cases c : i.val+1+j.val<n
    · rw [Nat.mod_eq_of_lt c];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  simp only [rot,changeBit,flat,dent,Fin.ext_iff,e]

theorem flatRep {b : Bool} {x : Word n} (e : rep hn x=rep hn (flat n b)) : x=flat n b := by
  obtain ⟨k,_,h⟩ := rep_rel e.symm
  exact h.symm

theorem weightZero {x : Word n} (h : weight x=0) : x=flat n false := by
  funext i
  have a := List.eq_nil_of_length_eq_zero h
  have := List.filter_eq_nil_iff.mp a i (List.mem_finRange i)
  exact Bool.eq_false_iff.mpr this

/-- Weight uniqueness at the light end. -/
theorem lightRep (hn : 0<n) {x : Word n} (h : weight x≤1) :
    x=flat n false ∨ rep hn x=rep hn (dent n false) := by
  by_cases z : ∃ i, x i=true
  · right
    obtain ⟨i,e⟩ := z
    have v := (changeWeight x i).1 e
    have f := weightZero (x:=changeBit x i) (by omega)
    have : x=changeBit (flat n false) i := by
      rw [←f];funext j;unfold changeBit;by_cases c : j=i <;> simp [c]
    rw [this];exact dentRep hn _ i
  left;funext i;exact Bool.eq_false_iff.mpr (fun t => z ⟨i,t⟩)

theorem heavyRep (hn : 0<n) {x : Word n} (h : n≤weight x+1) :
    x=flat n true ∨ rep hn x=rep hn (dent n true) := by
  by_cases z : ∃ i, x i=false
  · right
    obtain ⟨i,e⟩ := z
    have v := (changeWeight x i).2 e
    have w := Ladder.wt_neg (changeBit x i)
    have f := weightZero (x:=Ladder.flipAll (changeBit x i)) (by omega)
    have : x=changeBit (flat n true) i := by
      funext j
      have g := congrFun f j
      simp only [Ladder.flipAll,flat] at g
      unfold changeBit flat at *
      by_cases c : j=i
      · subst c;rw [if_pos rfl,e];rfl
      rw [if_neg c] at g ⊢;simpa using g
    rw [this];exact dentRep hn _ i
  left;funext i
  cases c : x i
  · exact absurd ⟨i,c⟩ z
  rfl

theorem weightFlat (b : Bool) : weight (flat n b)=if b then n else 0 := by
  cases b
  · simp [weight,flat]
  have e : (List.finRange n).filter (flat n true)=List.finRange n := List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [weight,e,List.length_finRange];rfl

theorem weightDent (hn : 0<n) (b : Bool) : weight (dent n b)=if b then n-1 else 1 := by
  have i : Fin n := ⟨0,hn⟩
  rw [←wt_eq (dentRep hn b i)]
  have v := changeWeight (flat n b) i
  cases b
  · have := v.2 rfl;rw [weightFlat] at this;simpa using this.symm
  have := v.1 rfl;rw [weightFlat] at this;simp at this ⊢;omega

theorem flatNbr {b : Bool} {x : Word n} (e : OrbAdj hn (flat n b) x) : rep hn x=rep hn (dent n b) := by
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (hitEdge.mpr e))
  exact (memHits.mp m).symm.trans (dentRep hn b i)
end light

/-! ## Terminal deletions -/
section ends
variable {hn : 0<n} {P : List (Word n)}

/-- In any spanning path a constant word is an end, and its weight-1 (or n-1) orbit is next to it. -/
theorem constEnd (S : Spans hn 0 P) (step : ∀ i u v, At P i u → At P (i+1) v → OrbAdj hn u v)
    (long : 2≤P.length) {b : Bool} {j : Nat} {d : Word n} (D : At P j d)
    (rd : rep hn d=rep hn (dent n b)) :
    (At P 0 (flat n b) ∧ j=1) ∨ (At P (P.length-1) (flat n b) ∧ j+2=P.length) := by
  obtain ⟨u,m,e⟩ := List.mem_map.mp (S.2.2 (flat n b) ⟨Nat.zero_le _,by
    rw [weightFlat];split <;> omega⟩)
  rw [flatRep e] at m
  obtain ⟨i,F⟩ := List.mem_iff_getElem.mp m
  change At P i (flat n b) at F
  have up : i+1<P.length → i+1=j := fun l =>
    repPos S.1 (hn:=hn) (⟨l,rfl⟩ : At P (i+1) P[i+1]) D ((flatNbr (step _ _ _ F ⟨l,rfl⟩)).trans rd.symm)
  have down : 0<i → i-1=j := fun l => by
    have q : i-1<P.length := by have := F.lt;omega
    refine repPos S.1 (hn:=hn) (⟨q,rfl⟩ : At P (i-1) P[i-1]) D ((flatNbr (OrbAdj.symm _ _ ?_)).trans rd.symm)
    exact step (i-1) _ _ ⟨q,rfl⟩ (by rwa [show i-1+1=i by omega])
  have l := F.lt
  by_cases i0 : i=0
  · subst i0;exact Or.inl ⟨F,(up (by omega)).symm⟩
  by_cases i1 : i+1<P.length
  · have := up i1;have := down (by omega);omega
  right
  rw [show P.length-1=i by omega]
  exact ⟨F,by have := down (by omega);omega⟩

/-- Exactly which vertices sit at the two ends: weights 0,1 first and n-1,n last. -/
theorem terminals (S : Spans hn 0 P) (step : ∀ i u v, At P i u → At P (i+1) v → OrbAdj hn u v)
    {i j : Nat} {c d : Word n} (A : At P i c) (rc : rep hn c=rep hn (dent n false))
    (B : At P j d) (rd : rep hn d=rep hn (dent n true)) (ij : i<j) (long : 5≤P.length) :
    At P 0 (flat n false) ∧ i=1 ∧ At P (P.length-1) (flat n true) ∧ j+2=P.length := by
  rcases constEnd S step (by omega) A rc with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases constEnd S step (by omega) B rd with ⟨c,d⟩|⟨c,d⟩
  · omega
  · exact ⟨a,b,c,d⟩
  · omega
  omega

/-- Deleting only the constants leaves exactly the band 1. -/
theorem bandOne (n3 : 3≤n) (S : Spans hn 0 P) (z : At P 0 (flat n false))
    (o : At P (P.length-1) (flat n true)) (long : 5≤P.length) :
    Spans hn 1 (cut P 1 (P.length-1)) := by
  have split : P=cut P 0 1++cut P 1 (P.length-1)++cut P (P.length-1) P.length := by
    rw [cut_join _ (by omega) (by omega),cut_join _ (by omega) (by omega),cut_all]
  have e : cut P (P.length-1) P.length=[flat n true] := by
    have := o.one;rwa [show P.length-1+1=P.length by omega] at this
  rw [z.one,e] at split
  have sub : ∀ x, x ∈ cut P 1 (P.length-1) → x ∈ P := fun x h => by rw [split];simp [h]
  refine ⟨?_,?_,?_⟩
  · have := S.1
    rw [split,List.map_append,List.map_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  · intro x h
    obtain ⟨k,k1,k2,K⟩ := in_cut h
    have ub := S.2.1 x (sub x h)
    refine ⟨?_,?_⟩
    · apply Nat.lt_of_not_ge;intro q
      have := repPos S.1 (hn:=hn) K z (by rw [weightZero (x:=x) (by omega)]);omega
    apply Nat.le_of_not_lt;intro q
    have w := Ladder.wt_neg x
    have f := weightZero (x:=Ladder.flipAll x) (by omega)
    have : x=flat n true := by
      funext i;have := congrFun f i;simpa [Ladder.flipAll,flat] using this
    have := repPos S.1 (hn:=hn) K o (by rw [this]);omega
  intro x h
  have m := S.2.2 x ⟨Nat.zero_le _,by have := h.2;omega⟩
  rw [split] at m
  simp only [List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at m
  rcases m with (m|m)|m
  · have := wt_eq m;rw [weightFlat] at this;have := h.1;simp at *;omega
  · exact m
  have := wt_eq m;rw [weightFlat] at this;have := h.2;simp at *;omega

/-- Deleting two vertices at each end leaves exactly the band 2. -/
theorem bandTwo (n5 : 5≤n) (S : Spans hn 0 P) (z : At P 0 (flat n false)) {c d : Word n}
    (z' : At P 1 c) (rc : rep hn c=rep hn (dent n false))
    (o' : At P (P.length-2) d) (rd : rep hn d=rep hn (dent n true)) (o : At P (P.length-1) (flat n true)) (long : 5≤P.length) :
    Spans hn 2 (cut P 2 (P.length-2)) := by
  have split : P=cut P 0 1++cut P 1 2++cut P 2 (P.length-2)++cut P (P.length-2) (P.length-1)
      ++cut P (P.length-1) P.length := by
    rw [cut_join _ (by omega) (by omega),cut_join _ (by omega) (by omega),
      cut_join _ (by omega) (by omega),cut_join _ (by omega) (by omega),cut_all]
  have e : cut P (P.length-1) P.length=[flat n true] := by
    have := o.one;rwa [show P.length-1+1=P.length by omega] at this
  have e' : cut P (P.length-2) (P.length-1)=[d] := by
    have := o'.one;rwa [show P.length-2+1=P.length-1 by omega] at this
  rw [z.one,z'.one,e,e'] at split
  have sub : ∀ x, x ∈ cut P 2 (P.length-2) → x ∈ P := fun x h => by rw [split];simp [h]
  refine ⟨?_,?_,?_⟩
  · have := S.1
    rw [split,List.map_append,List.map_append,List.map_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp this).1).1).2.1
  · intro x h
    obtain ⟨k,k1,k2,K⟩ := in_cut h
    refine ⟨?_,?_⟩
    · apply Nat.lt_of_not_ge;intro q
      rcases lightRep hn (x:=x) (by omega) with t|t
      · have := repPos S.1 (hn:=hn) K z (by rw [t]);omega
      have := repPos S.1 (hn:=hn) K z' (t.trans rc.symm);omega
    apply Nat.le_of_not_lt;intro q
    rcases heavyRep hn (x:=x) (by omega) with t|t
    · have := repPos S.1 (hn:=hn) K o (by rw [t]);omega
    have := repPos S.1 (hn:=hn) K o' (t.trans rd.symm);omega
  intro x h
  have m := S.2.2 x ⟨Nat.zero_le _,by have := h.2;omega⟩
  rw [split] at m
  simp only [List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at m
  have a := h.1
  have b := h.2
  rcases m with (((m|m)|m)|m)|m
  · have := wt_eq m;rw [weightFlat] at this;simp at this;omega
  · have := wt_eq (m.trans rc);rw [weightDent hn] at this;simp at this;omega
  · exact m
  · have := wt_eq (m.trans rd);rw [weightDent hn] at this;simp at this;omega
  have := wt_eq m;rw [weightFlat] at this;simp at this;omega
end ends

/-! ## The Pivots term -/
section chain
variable {α : Type} {E : α → α → Prop} {l : List α} {f : Nat → Nat} {p q : Nat → α}
  {start : α} {s K : Nat}

/-- Pivot `i` is at `f i` and its successor at `f i+1`; pivots move left as `i` grows.
Each pivot is joined to the current end. -/
theorem pivotTerm (step : ∀ i u v, At l i u → At l (i+1) v → E u v) (S : At l s start)
    (hp : ∀ i, i≤K → At l (f i) (p i)) (hq : ∀ i, i≤K → At l (f i+1) (q i))
    (dec : ∀ i, i<K → f (i+1)<f i) (low : ∀ i, i≤K → s≤f i)
    (link : ∀ i, i<K → E (p (i+1)) (q i)) (close : E (q K) start) :
    ∀ j i, i+j=K → ∀ t e x, E (p i) t → f i<e → At l e x → Pivots E start (cut l s (e+1)) x t := by
  intro j
  induction j with
  | zero =>
    intro i eq t e x a lt X
    have h : i=K := by omega
    subst h
    have lo := low i (Nat.le_refl _)
    rw [←cut_join l (show s≤f i+1 by omega) (show f i+1≤e+1 by omega)]
    exact .more (step _ _ _ (hp i (Nat.le_refl _)) (hq i (Nat.le_refl _)))
      (routeCut (hq i (Nat.le_refl _)) X (by omega) (fun a u v _ _ => step a u v)) a
      (.terminal (routeCut S (hp i (Nat.le_refl _)) lo (fun a u v _ _ => step a u v)) close)
  | succ j ih =>
    intro i eq t e x a lt X
    have lo := low i (by omega)
    rw [←cut_join l (show s≤f i+1 by omega) (show f i+1≤e+1 by omega)]
    exact .more (step _ _ _ (hp i (by omega)) (hq i (by omega)))
      (routeCut (hq i (by omega)) X (by omega) (fun a u v _ _ => step a u v)) a
      (ih (i+1) (by omega) (q i) (f i) (p i) (link i (by omega)) (dec i (by omega)) (hp i (by omega)))
end chain

/-! ## Protected word lists -/
/-- index i=0..(n-5)/2 of the r=1 pivots and successors -/
def oneP (n i : Nat) : W := if i=0 then fC n else pC n (2*i+1)
def oneQ (n i : Nat) : W := if i=0 then fD n else pD n (2*i+1)

/-- The finite protected set for r=2: n+1 words. -/
def need2 (n : Nat) : List W :=
  [eOne n,eTwo n,eSecond n,eTop n] ++
    (List.range ((n-3)/2)).flatMap (fun i => [pA n (2*i+2),pB n (2*i+2)])
/-- The finite protected set for r=1: n-1 words. -/
def need1 (n : Nat) : List W :=
  [eOne n,eTop n] ++ (List.range ((n-3)/2)).flatMap (fun i => [oneP n i,oneQ n i])

theorem need2_length (hn : 3≤n) (odd : n%2=1) : (need2 n).length=n+1 := by
  simp [need2,List.length_flatMap,List.map_const',List.sum_replicate_nat];omega
theorem need1_length (hn : 3≤n) (odd : n%2=1) : (need1 n).length=n-1 := by
  simp [need1,List.length_flatMap,List.map_const',List.sum_replicate_nat];omega

theorem need2_safe (hn : 7≤n) : ∀ w ∈ need2 n, Safe n w := by
  intro w h
  simp only [need2,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
    List.mem_range] at h
  rcases h with (e|e|e|e)|⟨i,l,e|e⟩ <;> subst e
  · exact Opus01.end_one (by omega)
  · exact Opus01.end_two (by omega)
  · exact Opus01.end_second (by omega)
  · exact Opus01.end_top (by omega)
  · exact Opus01.pivotA (by omega) (by omega) (by omega)
  exact safeB (by omega) hn

theorem need1_safe (hn : 7≤n) (odd : n%2=1) : ∀ w ∈ need1 n, Safe n w := by
  intro w h
  simp only [need1,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
    List.mem_range] at h
  rcases h with (e|e)|⟨i,l,e|e⟩ <;> subst e
  · exact Opus01.end_one (by omega)
  · exact Opus01.end_top (by omega)
  · unfold oneP;split
    · exact (Opus01.pivotFirst hn odd).1
    exact Opus01.pivotR1 (by omega) (by omega) hn
  unfold oneQ;split
  · exact (Opus01.pivotFirst hn odd).2
  exact safeD (by omega) hn

theorem tagOne (hn : 5≤n) : tag n (eOne n)=dent n false := by
  funext i
  have l := i.isLt
  have p := (Opus01.end_one hn).2.1
  rw [Opus01.tag_letter]
  unfold dent
  by_cases c : i.val+1=n
  · rw [if_pos c,show 1+i.val=n+0 by omega]
    exact (p.atAdd 0).trans (by letters n)
  rw [if_neg c];unfold eOne;letters n

theorem tagTop (h0 : 0<n) (hn : 5≤n) : rep h0 (tag n (eTop n))=rep h0 (dent n true) := by
  let i : Fin n := ⟨0,h0⟩
  rw [←dentRep h0 true i]
  congr 1
  funext j
  have l := j.isLt
  have p := (Opus01.end_top hn).2.1
  rw [Opus01.tag_letter]
  unfold changeBit flat
  by_cases c : j=i
  · rw [if_pos c,c];change eTop n (1+0)=false;unfold eTop;letters n
  rw [if_neg c]
  have c' : j.val≠0 := fun e => c (Fin.ext e)
  by_cases d : j.val+1=n
  · rw [show 1+j.val=n+0 by omega]
    exact (p.atAdd 0).trans (by letters n)
  unfold eTop;letters n

theorem oneP_zero : oneP n 0=fC n := rfl
theorem oneQ_zero : oneQ n 0=fD n := rfl
theorem oneP_succ (i : Nat) : oneP n (i+1)=pC n (2*i+3) := by
  rw [oneP,if_neg (by omega),show 2*(i+1)+1=2*i+3 by omega]
theorem oneQ_succ (i : Nat) : oneQ n (i+1)=pD n (2*i+3) := by
  rw [oneQ,if_neg (by omega),show 2*(i+1)+1=2*i+3 by omega]

/-! ## The two bands -/
section final
variable {hn : 0<n} {keep : Word n → Bool} {Q P : List (Word n)}

theorem pathStep (R : Dispatch.Protected hn keep Q P) :
    ∀ i u v, At P i u → At P (i+1) v → OrbAdj hn u v := by
  obtain ⟨_,_,r⟩ := R.path
  intro i u v a b
  obtain ⟨c,d,e⟩ := a.next b
  exact r.walk _ _ _ _ e

/-- What is constructed for the band r: the retained segment `l++m` of `P`, its Pivots term and tail.
`front` and `back` are the deleted vertices, `start` and `stop` the two ends of the segment. -/
def Closing (hn : 0<n) (r : Nat) (P front back : List (Word n)) (start stop : Word n) : Prop :=
  ∃ l m b c, P=front++(l++m)++back ∧ 3≤(l++m).length ∧ Spans hn r (l++m) ∧
    Pivots (OrbAdj hn) start l b stop ∧ Route (OrbAdj hn) c m stop ∧ OrbAdj hn b c

theorem Closing.band {r : Nat} {u v : Word n} {front back : List (Word n)}
    (h : Closing hn r P front back u v) : BandCycle hn r := by
  obtain ⟨_,_,_,_,_,sz,span,z,t,e⟩ := h
  exact X09_from_pivots sz span z t e

/-- Assembly from positions. -/
theorem assemble {r s e K : Nat} {f : Nat → Nat} {p q : Nat → Word n} {u v : Word n}
    (step : ∀ i u v, At P i u → At P (i+1) v → OrbAdj hn u v)
    (S : At P s u) (F : At P e v) (span : Spans hn r (cut P s (e+1)))
    (hp : ∀ i, i≤K → At P (f i) (p i)) (hq : ∀ i, i≤K → At P (f i+1) (q i))
    (dec : ∀ i, i<K → f (i+1)<f i) (low : ∀ i, i≤K → s≤f i)
    (link : ∀ i, i<K → OrbAdj hn (p (i+1)) (q i)) (close : OrbAdj hn (q K) u)
    (first : OrbAdj hn (p 0) v) (room : f 0+1<e) :
    Closing hn r P (cut P 0 s) (cut P (e+1) P.length) u v := by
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

theorem edgeTag {s t : Nat} (a : Kept keep x) (b : Kept keep y) (e : Edge (R x s) (R y t) n) :
    OrbAdj hn (tag n x) (tag n y) := taggedEdge hn a.per b.per e

/-- **r=2 under protection.** `need2 n` lists the only words whose protection is used. -/
theorem closing_two (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (K : ∀ w ∈ need2 n, keep (tag n w)=true) :
    Closing hn 2 P [flat n false,tag n (eOne n)] [tag n (eTop n),flat n true]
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
  refine assemble (K:=(n-5)/2) (f:=f) (p:=fun i => tag n (pA n (2*i+2)))
    (q:=fun i => tag n (pB n (2*i+2))) step I2 J3 span (fun i l => (hf i (by omega)).1)
    (fun i l => (hf i (by omega)).2) ?_ (fun k l => by have := low k (by omega);omega) ?_ ?_ ?_ room
  · intro k l
    exact (ga (k+1) (by omega)).before (ga k (by omega)) R
      (downA n7 (by omega) (by omega)) (hf (k+1) (by omega)).1 (hf k (by omega)).1
  · intro k l
    exact OrbAdj.symm _ _ (edgeTag (gb k (by omega)) (ga (k+1) (by omega)) (linkA n7 (by omega) (by omega)))
  · have e : 2*((n-5)/2)+2=n-3 := by omega
    have := gb ((n-5)/2) (by omega)
    simp only [e] at this ⊢
    exact edgeTag this g2 (linkLastA n7)
  exact OrbAdj.symm _ _ (edgeTag g3 (ga 0 (by omega)) (linkEndA n7))

theorem band_two_of_protected (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (K : ∀ w ∈ need2 n, keep (tag n w)=true) : BandCycle hn 2 := (closing_two n7 odd R K).band

theorem nextOneP (n7 : 7≤n) (odd : n%2=1) (i : Nat) (l : 2*i+1≤n-4) :
    OriginalNext n (oneP n i) (oneQ n i) := by
  cases i with
  | zero => exact nextFirst n7 odd
  | succ i => rw [oneP_succ,oneQ_succ];exact nextC n7 odd (by omega) (by omega) (by omega)

theorem belowOneP (n7 : 7≤n) (i : Nat) (l : 2*i+1≤n-4) : oneP n i ≺ eOne n := by
  cases i with
  | zero =>
    rw [oneP_zero]
    exact belowOne (by unfold fC;letters n) 2 (by omega) (by omega)
      (by intro j _ _;unfold fC;letters n) (by unfold fC;letters n)
  | succ i =>
    rw [oneP_succ]
    exact belowOne (by unfold pC;letters n) (2*i+3+1) (by omega) (by omega)
      (by intro j _ _;unfold pC;letters n) (by unfold pC;letters n)

/-- **r=1 under protection.** -/
theorem closing_one (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (K : ∀ w ∈ need1 n, keep (tag n w)=true) :
    Closing hn 1 P [flat n false] [flat n true] (tag n (eOne n)) (tag n (eTop n)) := by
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
  refine assemble (K:=(n-5)/2) (f:=f) (p:=fun i => tag n (oneP n i))
    (q:=fun i => tag n (oneQ n i)) step I1 J4 span (fun i l => (hf i (by omega)).1)
    (fun i l => (hf i (by omega)).2) (fun k l => down k (by omega))
    (fun k l => by have := low k (by omega);omega) ?_ ?_ ?_ room
  · intro k l
    apply OrbAdj.symm
    have a := gb k (by omega)
    have b := ga (k+1) (by omega)
    cases k with
    | zero => exact edgeTag a b (linkFirstC n7)
    | succ k =>
      change OrbAdj hn (tag n (oneQ n (k+1))) (tag n (oneP n (k+1+1)))
      rw [oneQ_succ] at a ⊢
      rw [oneP_succ] at b ⊢
      exact edgeTag a b (linkC n7 (by omega) (by omega))
  · have a := gb ((n-5)/2) (by omega)
    obtain ⟨t,e⟩ : ∃ t, (n-5)/2=t+1 := ⟨(n-7)/2,by omega⟩
    change OrbAdj hn (tag n (oneQ n ((n-5)/2))) _
    rw [e,oneQ_succ,show 2*t+3=n-4 by omega] at a ⊢
    exact edgeTag a g1 (linkLastC n7)
  exact OrbAdj.symm _ _ (edgeTag g4 (ga 0 (by omega)) (linkEndC n7))

theorem band_one_of_protected (n7 : 7≤n) (odd : n%2=1) (R : Dispatch.Protected hn keep Q P)
    (K : ∀ w ∈ need1 n, keep (tag n w)=true) : BandCycle hn 1 := (closing_one n7 odd R K).band

theorem keepSafe (s : Safe n w) : DD.Blocks.keep (n:=n) [] (tag n w)=true :=
  retained.mpr ⟨w,Or.inr s,rfl⟩

/-- One and the same `Q` and `P` serve both bands. -/
theorem closings (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) :
    ∃ Q P, Dispatch.Protected hn (DD.Blocks.keep (n:=n) []) Q P ∧
      Closing hn 2 P [flat n false,tag n (eOne n)] [tag n (eTop n),flat n true]
        (tag n (eTwo n)) (tag n (eSecond n)) ∧
      Closing hn 1 P [flat n false] [flat n true] (tag n (eOne n)) (tag n (eTop n)) := by
  obtain ⟨Q,P,R⟩ := Dispatch.protectedBase hn odd
  exact ⟨Q,P,R,closing_two n7 odd R (fun w h => keepSafe (need2_safe n7 w h)),
    closing_one n7 odd R (fun w h => keepSafe (need1_safe n7 odd w h))⟩

/-- **The two widest bands, for every odd n≥7, without further hypotheses.** -/
theorem band_two (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) : BandCycle hn 2 := by
  obtain ⟨_,_,_,c,_⟩ := closings hn n7 odd;exact c.band
theorem band_one (hn : 0<n) (n7 : 7≤n) (odd : n%2=1) : BandCycle hn 1 := by
  obtain ⟨_,_,_,_,c⟩ := closings hn n7 odd;exact c.band

/-! ### Standalone successors, as links in the full ordered list -/
theorem link_two (O : Ordered hn Q) (n7 : 7≤n) (odd : n%2=1) (z2 : 2≤z) (ev : z%2=0) (zn : z≤n-3) :
    Link (tag n (pA n z)) (tag n (pB n z)) Q := locate O (nextA n7 odd z2 ev zn) (safeB z2 n7).2.2.1
theorem link_one (O : Ordered hn Q) (n7 : 7≤n) (odd : n%2=1) (z3 : 3≤z) (oz : z%2=1) (zn : z≤n-4) :
    Link (tag n (pC n z)) (tag n (pD n z)) Q := locate O (nextC n7 odd z3 oz zn) (safeD z3 n7).2.2.1
theorem link_first (O : Ordered hn Q) (n7 : 7≤n) (odd : n%2=1) :
    Link (tag n (fC n)) (tag n (fD n)) Q :=
  locate O (nextFirst n7 odd) (Opus01.pivotFirst n7 odd).2.2.2.1
end final

/-! ## Listed letters of the pivots, to compare with the printed formulas (letters indexed from 0) -/
theorem listed (p : Per w n) (i : Fin n) :
    tag n w i=if i.val+1=n then w 0 else w (i.val+1) := by
  rw [Opus01.tag_letter]
  split
  · rw [show 1+i.val=n+0 by omega];exact p.atAdd 0
  rw [Nat.add_comm]

macro "list_eq" n:ident : tactic => `(tactic| (
  split
  · first
    | exact (two_at (n:=$n) (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
    | exact (three_at (n:=$n) (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  first
  | exact (two_at (n:=$n) (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  | exact (three_at (n:=$n) (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))))

/-- `A_z = 0^z 1^{n-z-2} 0 1` -/
theorem listed_A (n7 : 7≤n) (z2 : 2≤z) (zn : z≤n-3) (i : Fin n) :
    tag n (pA n z) i=decide ((z≤i.val ∧ i.val<n-2) ∨ i.val=n-1) := by
  have l := i.isLt
  rw [listed (w:=pA n z) (Opus01.pivotA z2 zn (by omega)).2.1];unfold pA;list_eq n
/-- `B_z = 0^z 1^{n-z-4} 0 1 0 1` for z≤n-5 -/
theorem listed_B (n7 : 7≤n) (z2 : 2≤z) (zn : z≤n-5) (i : Fin n) :
    tag n (pB n z) i=decide ((z≤i.val ∧ i.val<n-4) ∨ i.val=n-3 ∨ i.val=n-1) := by
  have l := i.isLt
  rw [listed (w:=pB n z) (safeB z2 n7).2.1];unfold pB;rw [if_pos zn];list_eq n
/-- `B_{n-3} = 0^{n-4} 1 1 0 1` -/
theorem listed_B_last (n7 : 7≤n) (i : Fin n) :
    tag n (pB n (n-3)) i=decide (i.val=n-4 ∨ i.val=n-3 ∨ i.val=n-1) := by
  have l := i.isLt
  rw [listed (w:=pB n (n-3)) (safeB (by omega) n7).2.1];unfold pB;rw [if_neg (show ¬(n-3≤n-5) by omega)];list_eq n
/-- first r=1 pivot `0 1^{n-5} 0 1 1 1` -/
theorem listed_first (n7 : 7≤n) (odd : n%2=1) (i : Fin n) :
    tag n (fC n) i=decide ((1≤i.val ∧ i.val<n-4) ∨ n-3≤i.val) := by
  have l := i.isLt
  rw [listed (w:=fC n) (Opus01.pivotFirst n7 odd).1.2.1];unfold fC;list_eq n
/-- later r=1 pivots `0^z 1 0 1^{n-z-2}`; the exponent printed in Band-Cycles.pdf is one too small -/
theorem listed_C (n7 : 7≤n) (z3 : 3≤z) (zn : z≤n-4) (i : Fin n) :
    tag n (pC n z) i=decide (i.val=z ∨ z+2≤i.val) := by
  have l := i.isLt
  rw [listed (w:=pC n z) (Opus01.pivotR1 z3 zn n7).2.1];unfold pC;list_eq n
end Opus02

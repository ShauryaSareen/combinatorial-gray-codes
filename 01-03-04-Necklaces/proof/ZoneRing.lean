import RunCuts
/-! The exceptional branch n=3d, d=2x+1≥7. Blocks: `A = 1 0 1^{d-3} 0`, `B = 1 0 1^{d-2}`,
`C = 1 0 1^{d-5} 0 1 0`. The words `BBB`, `ABA`, `CBA`, `CAA` lie in zones of the root `A`;
`CAB` and `CBB` do not. -/
namespace Opus01
open DD DD.Blocks

/-- index `j` lies in a zero run -/
def Zer (j : Nat) : Nat → Runs → Prop
  | _,[] => False
  | a,(o,z)::L => (a+o≤j ∧ j<a+o+z) ∨ Zer j (a+o+z) L

theorem zer_low {j : Nat} : ∀ (L : Runs) (a : Nat), Zer j a L → a≤j := by
  intro L
  induction L with
  | nil => intro a h;exact h.elim
  | cons p L ih =>
    intro a h
    rcases h with h|h
    · omega
    have := ih _ h;omega

theorem zer_get (e : Nat) : ∀ (L : Runs) (i a : Nat), i<RunWords.size L+e →
    ((RunWords.word L++List.replicate e true).getD i false=false ↔ Zer (a+i) a L) := by
  intro L
  induction L with
  | nil =>
    intro i a l
    simp only [RunWords.size,List.map_nil,List.sum_nil,Nat.zero_add] at l
    simp [RunWords.word,Zer,l]
  | cons p L ih =>
    obtain ⟨o,z⟩ := p
    intro i a l
    rw [size_cons] at l
    rw [RunWords.word_cons,List.append_assoc,List.getD_eq_getElem?_getD]
    have bl : (RunWords.block (o,z)).length=o+z := by simp [RunWords.block]
    by_cases c : i<o+z
    · rw [List.getElem?_append_left (by omega)]
      have no : ¬Zer (a+i) (a+o+z) L := fun h => by have := zer_low _ _ h;omega
      have g : ((RunWords.block (o,z))[i]?).getD false=decide (i<o) := by
        unfold RunWords.block
        by_cases q : i<o
        · rw [List.getElem?_append_left (by simpa using q)];simp [q]
        rw [List.getElem?_append_right (by simp;omega)];simp [q,show i-o<z by omega]
      rw [g]
      simp only [Zer,no,or_false,decide_eq_false_iff_not];omega
    rw [List.getElem?_append_right (by omega),bl,←List.getD_eq_getElem?_getD,ih (i-(o+z)) (a+o+z) (by omega)]
    rw [show a+o+z+(i-(o+z))=a+i by omega]
    simp only [Zer]
    constructor
    · exact Or.inr
    rintro (h|h)
    · omega
    exact h

theorem RunForm.zer {L : Runs} {e j : Nat} (r : RunForm n L e) (l : j<n) :
    runS n L e j=false ↔ Zer j 0 L := by
  have := zer_get e L j 0 (by have := r.len;omega)
  rw [Nat.zero_add] at this
  rw [←this]
  unfold runS loop;rw [Nat.mod_eq_of_lt l]

theorem bext {a b : Bool} (h : a=false ↔ b=false) : a=b := by
  revert h;cases a <;> cases b <;> decide

macro "zeros" : tactic => `(tactic| simp only [Zer,or_false])
macro "runform" : tactic => `(tactic| (
  refine ⟨?_,?_,by simp⟩
  · simp only [RunWords.size,List.map,List.sum_cons,List.sum_nil];omega
  · change Opus01.Pos _;simp only [pos_cons,pos_nil,and_true];omega))

/-- A period-3d word starting `101` with no `10` at any admissible root length below d avoids every zone, if its
first block disagrees with the second and its third block has even weight. -/
theorem safe_ring {w : W} {d : Nat} (nd : n=3*d) (d5 : 5≤d) (bw : Big w) (pw : Per w n) (w0 : w 0=true)
    (w2 : w 2=true) (away : ∀ i k, 5≤i → i%2=1 → 5*i≤n → n=i*k → ¬Ten w i)
    (away3 : ¬(Ten w 3 ∧ Ten w 6))
    (first : ∃ j, j+1<d ∧ w j≠w (d+j)) (third : P (R w (d*2)) d=false) : Safe n w := by
  apply safe_of_no_zone bw pw w0
  intro h m D size even len z
  have hl := D.long
  by_cases m2 : m=2
  · subst m2
    obtain rfl : d=h+1 := by omega
    have pw' : Per w ((h+1)*(2+1)) := len ▸ pw
    rcases (zone_iff D size even bw pw').mp z with t|⟨_,s⟩|⟨q,_⟩
    · obtain ⟨j,jd,ne⟩ := first
      obtain ⟨c,a⟩ := t 0 (by omega)
      obtain ⟨c',b⟩ := t 1 (by omega)
      rw [Nat.mul_zero,r0] at a
      rw [Nat.mul_one] at b
      apply ne
      have a := (a j (by omega)).trans (altPre (x:=D.A) c j (by omega)).symm
      have b := (b j (by omega)).trans (altPre (x:=D.A) c' j (by omega)).symm
      exact a.trans b.symm
    · have := s.2.2.par
      rw [third,D.ao] at this;contradiction
    omega
  have m4 : 4≤m := by omega
  have big := Nat.mul_le_mul_left (h+1) (show 5≤m+1 by omega)
  by_cases h2 : h=2
  · subst h2
    rcases zone_three D size even bw (len ▸ pw) z with t|s
    · exact away3 ⟨t 1 (by omega),t 2 (by omega)⟩
    have := s.zeros 2 (by omega) (by omega)
    rw [w2] at this;contradiction
  have ho := D.odd
  rcases zone_fine D size even bw (len ▸ pw) z with t|s
  · exact away (h+1) (m+1) (by omega) ho (by omega) len t.second
  exact away (h+1) (m+1) (by omega) ho (by omega) len ⟨s.b2,s.z2 1 (by omega) (by have := D.odd;omega)⟩

/-- letters of a run-list word, as linear facts -/
theorem letFalse {w : W} {q : Nat → Prop} (f : ∀ j, j<n → (w j=false ↔ q j)) {j : Nat} (l : j<n) (h : q j) :
    w j=false := (f j l).mpr h
theorem letTrue {w : W} {q : Nat → Prop} (f : ∀ j, j<n → (w j=false ↔ q j)) {j : Nat} (l : j<n) (h : ¬q j) :
    w j=true := by
  cases e : w j with
  | true => rfl
  | false => exact absurd ((f j l).mp e) h

/-- weight of a block `1 0 1^{d-2}` with d odd -/
theorem blockEven {w : W} {d : Nat} (d5 : 5≤d) (odd : d%2=1) (w0 : w 0=true) (w1 : w 1=false)
    (h : ∀ j, j+2<d → w (2+j)=true) : P w d=false := by
  have := flatPar w0 w1 (d-2) (fun j l => h j (by omega))
  rw [show 2+(d-2)=d by omega] at this
  rw [this];exact decide_eq_false (by omega)

/-! ### the two harmless words -/
theorem ext_CAB (n x a0 a1 a2 : Nat) (_ : 17≤n) (_ : n%2=1) (_ : 3≤x) (_ : n=6*x+3) (_ : a0+(4)=2*x)
    (_ : a1+(2)=2*x) (_ : a2+(1)=2*x) :
    SafeRun n [(1,1),(a0,1),(1,1),(1,1),(a1,1),(1,1)] (a2) := by
  have r : RunForm n [(1,1),(a0,1),(1,1),(1,1),(a1,1),(1,1)] a2 := by runform
  have bw : Big (runS n [(1,1),(a0,1),(1,1),(1,1),(a1,1),(1,1)] a2) := by
    refine big_crit 6 r.len r.pos ?_;crunch
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  refine ⟨r,?_⟩
  have pw : Per (runS n [(1,1),(a0,1),(1,1),(1,1),(a1,1),(1,1)] a2) n := RunForm.per
  revert bw f pw
  generalize runS n [(1,1),(a0,1),(1,1),(1,1),(a1,1),(1,1)] a2=w
  intro bw f pw
  refine safe_ring (d:=2*x+1) (by omega) (by omega) bw pw (letTrue f (by omega) (by omega))
    (letTrue f (by omega) (by omega)) ?_ ?_ ⟨2*x-2,by omega,?_⟩ ?_
  · intro i k i3 io i5 nk t
    have a := (f (i+1) (by omega)).mp t.2
    have b : ¬w i=false := by rw [t.1];decide
    rw [f i (by omega)] at b
    have : i=5 := by omega
    subst this;omega
  · rintro ⟨t,u⟩
    have a := (f (3+1) (by omega)).mp t.2
    have b : ¬w 6=false := by rw [u.1];decide
    rw [f 6 (by omega)] at b;omega
  · rw [letFalse f (by omega) (by omega),letTrue f (by omega) (by omega)];decide
  exact blockEven (by omega) (by omega) (letTrue f (by omega) (by omega)) (letFalse f (by omega) (by omega))
    (fun j l => letTrue f (by omega) (by omega))

theorem ext_CBB (n x a0 a1 : Nat) (_ : 17≤n) (_ : n%2=1) (_ : 3≤x) (_ : n=6*x+3) (_ : a0+(4)=2*x)
    (_ : a1+(1)=2*x) :
    SafeRun n [(1,1),(a0,1),(1,1),(1,1),(2*x,1)] (a1) := by
  have r : RunForm n [(1,1),(a0,1),(1,1),(1,1),(2*x,1)] a1 := by runform
  have bw : Big (runS n [(1,1),(a0,1),(1,1),(1,1),(2*x,1)] a1) := by
    refine big_crit 6 r.len r.pos ?_;crunch
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  refine ⟨r,?_⟩
  have pw : Per (runS n [(1,1),(a0,1),(1,1),(1,1),(2*x,1)] a1) n := RunForm.per
  revert bw f pw
  generalize runS n [(1,1),(a0,1),(1,1),(1,1),(2*x,1)] a1=w
  intro bw f pw
  refine safe_ring (d:=2*x+1) (by omega) (by omega) bw pw (letTrue f (by omega) (by omega))
    (letTrue f (by omega) (by omega)) ?_ ?_ ⟨2*x-2,by omega,?_⟩ ?_
  · intro i k i3 io i5 nk t
    have a := (f (i+1) (by omega)).mp t.2
    have b : ¬w i=false := by rw [t.1];decide
    rw [f i (by omega)] at b
    have : i=5 := by omega
    subst this;omega
  · rintro ⟨t,u⟩
    have a := (f (3+1) (by omega)).mp t.2
    have b : ¬w 6=false := by rw [u.1];decide
    rw [f 6 (by omega)] at b;omega
  · rw [letFalse f (by omega) (by omega),letTrue f (by omega) (by omega)];decide
  exact blockEven (by omega) (by omega) (letTrue f (by omega) (by omega)) (letFalse f (by omega) (by omega))
    (fun j l => letTrue f (by omega) (by omega))

/-! ### the four words inside zones -/
/-- For d=2x+1≥7: the root `A=1 0 1^{d-3} 0` with its first auxiliary block `C=1 0 1^{d-5} 0 1 0` and `H=A`. -/
theorem ringRoot {x : Nat} (x3 : 3≤x) : ∃ D : Data (2*x),
    (∀ j, j<2*x+1 → (D.A j=false ↔ j=1 ∨ j=2*x)) ∧ D.H=D.A ∧
    (∀ j, j<2*x+1 → (D.G j=false ↔ j=1 ∨ j=2*x-2 ∨ j=2*x)) := by
  obtain ⟨D,e⟩ := ringData (d:=2*x+1) (by omega) (by omega)
  have fA : ∀ j, j<2*x+1 → (D.A j=false ↔ j=1 ∨ j=2*x) := by
    intro j l
    rw [e,twoL (by omega),decide_eq_false_iff_not];omega
  have pA : Per D.A (2*x+1) := D.prim.2.1
  have ev : P D.A (2*x-2+1)=false := by
    have := flatPar (w:=D.A) (letTrue fA (by omega) (by omega)) (letFalse fA (by omega) (by omega)) (2*x-3)
      (fun j l => letTrue fA (by omega) (by omega))
    rw [show 2+(2*x-3)=2*x-2+1 by omega] at this
    rw [this];exact decide_eq_false (by omega)
  -- the candidate C
  have fC : ∀ j, j<2*x+1 → (DD.flip D.A (2*x+1) (2*x-2) j=false ↔ j=1 ∨ j=2*x-2 ∨ j=2*x) := by
    intro j l
    by_cases c : j=2*x-2
    · rw [c,flipAt _ (by omega),letTrue fA (by omega) (by omega)];simp
    rw [flipEq _ l c,fA j l];omega
  have bC : Big (DD.flip D.A (2*x+1) (2*x-2)) := by
    have r : RunForm (2*x+1) [(1,1),(2*x-4,1),(1,1)] 0 := by runform
    have b : Big (runS (2*x+1) [(1,1),(2*x-4,1),(1,1)] 0) := by
      refine big_crit 6 r.len r.pos ?_
      obtain ⟨u,hu⟩ : ∃ u, 2*x=u+4 := ⟨2*x-4,by omega⟩
      rw [show 2*x-4=u by omega];crunch
    have q : runS (2*x+1) [(1,1),(2*x-4,1),(1,1)] 0=DD.flip D.A (2*x+1) (2*x-2) := by
      apply EqP.all _ RunForm.per (loopPer _ _) (by omega : 0<2*x+1)
      intro j l
      apply bext
      refine (r.zer l).trans (Iff.trans ?_ (fC j l).symm);simp only [Zer,or_false];omega
    rw [←q];exact b
  have nC : OriginalNext (2*x+1) (DD.flip D.A (2*x+1) (2*x-2)) D.A :=
    innerNext (by omega) pA D.big bC ev (letTrue fA (by omega) (by omega))
      (fun j a b => letFalse fA b (by omega))
  rcases D.kind with ⟨nG,_,_,hH⟩|⟨_,top,_⟩
  · have : D.G=DD.flip D.A (2*x+1) (2*x-2) := by
      apply Classical.byContradiction;intro ne
      by_cases c : D.G ≺ DD.flip D.A (2*x+1) (2*x-2)
      · exact nC.gap _ nG.px nG.bx nG.lt c
      exact nG.gap _ nC.px nC.bx nC.lt (LeG.strict c (Ne.symm ne))
    exact ⟨D,fA,hH,by rw [this];exact fC⟩
  have := top (2*x-2+1) (by omega) (by omega)
  rw [ev] at this;contradiction

theorem unsafeOf {x n : Nat} {w : W} (len : n=6*x+3) (D : Data (2*x)) (bw : Big w) (pw : Per w n)
    (h : TerminalBlocks D 2 w ∨ ShortBlocks D w) : ¬Safe n w := by
  have e : n=(2*x+1)*(2+1) := by omega
  have := D.long
  intro s
  refine s.2.2.2 ⟨2*x,2,D,Nat.le_refl 2,rfl,e⟩ ((zone_iff D (Nat.le_refl 2) rfl bw (e ▸ pw)).mpr ?_)
  rcases h with h|h
  · exact Or.inl h
  exact Or.inr (Or.inl ⟨rfl,h⟩)

/-- letters of `alt h A c` -/
theorem altLet {A : W} {x : Nat} (fA : ∀ j, j<2*x+1 → (A j=false ↔ j=1 ∨ j=2*x)) (c : Bool) :
    ∀ j, j<2*x+1 → (alt (2*x) A c j=false ↔ j=1 ∨ (j=2*x ∧ c=false)) := by
  intro j l
  cases c with
  | false => simp only [alt,Bool.false_eq_true,if_false,and_true];exact fA j l
  | true =>
    simp only [alt,if_true]
    by_cases q : j=2*x
    · rw [q,flipAt _ (by omega),letFalse fA (by omega) (by omega)];simp;omega
    rw [flipEq _ l q,fA j l];simp [q]
section
variable {n x a0 a1 a2 : Nat}
/-- `BBB`, the special sink -/
theorem unsafe_BBB (x3 : 3≤x) (nx : n=6*x+3) (h : a0+1=2*x) :
    Big (runS n [(1,1),(2*x,1),(2*x,1)] a0) ∧ ¬Safe n (runS n [(1,1),(2*x,1),(2*x,1)] a0) := by
  have r : RunForm n [(1,1),(2*x,1),(2*x,1)] a0 := by runform
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  obtain ⟨D,fA,_,_⟩ := ringRoot x3
  have e : runS n [(1,1),(2*x,1),(2*x,1)] a0=mate D := by
    have pm : Per (mate D) n := by
      have p : Per (mate D) (2*x+1) := matePer D
      funext i
      rw [R,show n+i=(2*x+1)+((2*x+1)+((2*x+1)+i)) by omega,p.atAdd,p.atAdd,p.atAdd]
    have q : ∀ j, j<2*x+1 → (mate D j=false ↔ j=1) := by
      intro j l
      have := altLet fA true j l
      simpa [alt] using this
    apply EqP.all _ RunForm.per pm (by omega : 0<n)
    intro j l
    apply bext
    have p : Per (mate D) (2*x+1) := matePer D
    refine (f j l).trans ?_
    by_cases c : j<2*x+1
    · rw [q j c];omega
    by_cases c' : j<4*x+2
    · rw [show j=(2*x+1)+(j-(2*x+1)) by omega,p.atAdd,q _ (by omega)];omega
    rw [show j=(2*x+1)+((2*x+1)+(j-(4*x+2))) by omega,p.atAdd,p.atAdd,q _ (by omega)];omega
  have J : (2*x+1)*(2+1)=n := by omega
  have t := (D.tert 2).by'
  rw [e]
  exact ⟨t,mate_unsafe ⟨2*x,2,D,Nat.le_refl 2,rfl,J.symm⟩⟩

/-- `ABA`: first end of the R cut -/
theorem unsafe_ABA (x3 : 3≤x) (nx : n=6*x+3) (h : a1+2=2*x) :
    Big (runS n [(1,1),(a1,1),(1,1),(2*x,1),(a1,1)] 0) ∧ ¬Safe n (runS n [(1,1),(a1,1),(1,1),(2*x,1),(a1,1)] 0) := by
  have r : RunForm n [(1,1),(a1,1),(1,1),(2*x,1),(a1,1)] 0 := by runform
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  obtain ⟨D,fA,hH,fG⟩ := ringRoot x3
  have bw : Big (runS n [(1,1),(a1,1),(1,1),(2*x,1),(a1,1)] 0) := by
    refine big_crit 6 r.len r.pos ?_;crunch
  refine ⟨bw,unsafeOf nx D bw RunForm.per (Or.inl ?_)⟩
  intro j j2
  have j3 : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases j3 with rfl|rfl|rfl
  · refine ⟨false,fun i l => bext ?_⟩
    rw [altLet fA false i l,R,f _ (by omega)];simp;omega
  · refine ⟨true,fun i l => bext ?_⟩
    rw [altLet fA true i l,R,f _ (by omega)];simp;omega
  refine ⟨false,fun i l => bext ?_⟩
  rw [altLet fA false i l,R,f _ (by omega)];simp;omega

/-- `CBA`: second end of the R cut and an end of the R switch -/
theorem unsafe_CBA (x3 : 3≤x) (nx : n=6*x+3) (h : a1+2=2*x) (h2 : a2+4=2*x) :
    Big (runS n [(1,1),(a2,1),(1,1),(1,1),(2*x,1),(a1,1)] 0) ∧ ¬Safe n (runS n [(1,1),(a2,1),(1,1),(1,1),(2*x,1),(a1,1)] 0) := by
  have r : RunForm n [(1,1),(a2,1),(1,1),(1,1),(2*x,1),(a1,1)] 0 := by runform
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  obtain ⟨D,fA,hH,fG⟩ := ringRoot x3
  have bw : Big (runS n [(1,1),(a2,1),(1,1),(1,1),(2*x,1),(a1,1)] 0) := by
    refine big_crit 6 r.len r.pos ?_;crunch
  refine ⟨bw,unsafeOf nx D bw RunForm.per (Or.inr ?_)⟩
  refine ⟨fun i l => bext ?_,⟨true,fun i l => bext ?_⟩,fun i l => bext ?_⟩
  · rw [fG i l,f _ (by omega)];omega
  · rw [hH,altLet fA true i l,R,f _ (by omega)];simp;omega
  rw [fA i l,R,f _ (by omega)];omega

/-- `CAA`: an end of the R switch -/
theorem unsafe_CAA (x3 : 3≤x) (nx : n=6*x+3) (h : a1+2=2*x) (h2 : a2+4=2*x) :
    Big (runS n [(1,1),(a2,1),(1,1),(1,1),(a1,1),(1,1),(a1,1)] 0) ∧ ¬Safe n (runS n [(1,1),(a2,1),(1,1),(1,1),(a1,1),(1,1),(a1,1)] 0) := by
  have r : RunForm n [(1,1),(a2,1),(1,1),(1,1),(a1,1),(1,1),(a1,1)] 0 := by runform
  have f := fun j (l : j<n) => r.zer l
  simp only [Zer,or_false] at f
  obtain ⟨D,fA,hH,fG⟩ := ringRoot x3
  have bw : Big (runS n [(1,1),(a2,1),(1,1),(1,1),(a1,1),(1,1),(a1,1)] 0) := by
    refine big_crit 6 r.len r.pos ?_;crunch
  refine ⟨bw,unsafeOf nx D bw RunForm.per (Or.inr ?_)⟩
  refine ⟨fun i l => bext ?_,⟨false,fun i l => bext ?_⟩,fun i l => bext ?_⟩
  · rw [fG i l,f _ (by omega)];omega
  · rw [hH,altLet fA false i l,R,f _ (by omega)];simp;omega
  rw [fA i l,R,f _ (by omega)];omega
end
end Opus01

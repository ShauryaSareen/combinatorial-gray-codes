import RunLetters
import First
/-! The root `A = 1 0 1^{x-2} 0` of length x+1 = n/3 (x even, x ≥ 6): its blocks A, B, C, the words built
from them as run lists, and avoidance of every other repair zone. -/
namespace Opus05
open DD DD.Blocks DD.Blocks.Repair Opus01 Board4
variable {x : Nat} {w : W}

/-- letters of `C = 1 0 1^{x-4} 0 1 0` -/
def lC (x : Nat) : W := fun j => decide (j≠1 ∧ j+2≠x ∧ j≠x)
/-- letters of `A` (b = false) and of `B = 1 0 1^{x-1}` (b = true) -/
def lA (x : Nat) (b : Bool) : W := fun j => decide (j≠1 ∧ (b=true ∨ j≠x))

structure Ring (x : Nat) (D : Data x) : Prop where
  six : 6≤x
  even : x%2=0
  A : ∀ b, EqP (alt x D.A b) (lA x b) (x+1)
  G : EqP D.G (lC x) (x+1)
  H : D.H=D.A

theorem ringA (h : 6≤x) (D : Data x) (e : D.A=twoRun 1 (x-2) 1 0) (b : Bool) :
    EqP (alt x D.A b) (lA x b) (x+1) := by
  have a : EqP D.A (lA x false) (x+1) := by
    intro j l
    rw [e,twoL (by omega)]
    exact decide_eq_decide.mpr (by simp;omega)
  intro j l
  cases b with
  | false => exact a j l
  | true =>
    by_cases g : j=x
    · subst g
      rw [alt,if_pos rfl,flipAt _ (by omega),a _ (by omega)]
      simp [lA];omega
    rw [alt,if_pos rfl,flipEq _ l g,a j l]
    exact decide_eq_decide.mpr (by simp;omega)

theorem ring_exists (h : 6≤x) (ev : x%2=0) : ∃ D : Data x, Ring x D := by
  obtain ⟨D,e⟩ : ∃ D : Data x, D.A=twoRun 1 (x-2) 1 0 := ringData (d:=x+1) (by omega) (by omega)
  refine ⟨D,h,ev,ringA h D e,?_,?_⟩
  all_goals
    have L : ∀ j, j<x+1 → D.A j=decide (j≠1 ∧ j≠x) := by
      intro j l
      have := ringA h D e false j l
      rw [show alt x D.A false=D.A from rfl] at this
      rw [this];exact decide_eq_decide.mpr (by simp)
    have A0 : D.A 0=true := by rw [L 0 (by omega)];simp;omega
    have A1 : D.A 1=false := by rw [L 1 (by omega)];simp
    have par : ∀ t, t≤x-2 → P D.A (2+t)=decide (t%2=0) := fun t l =>
      flatPar A0 A1 t (fun j lj => by rw [L _ (by omega)];exact decide_eq_true (by omega))
    have reg : OriginalNext (x+1) D.G D.A ∧ Edge D.G D.A (x+1) ∧ P D.G (x+1)=false ∧ D.H=D.A := by
      rcases D.kind with g|⟨_,top,_⟩
      · exact g
      have := top 3 (by omega) (by omega)
      rw [show 3=2+1 from rfl,par 1 (by omega)] at this
      contradiction
  · obtain ⟨q,ed,pg,_⟩ := reg
    let C := threeTail 1 (x-4) 1
    have pc : Per C (x+1) := by
      have := threePer (a:=1) (b:=x-4) (f:=1)
      rwa [show 1+(x-4)+1+3=x+1 by omega] at this
    have bc : Big C := flatTailBig (by omega)
    have LC : ∀ j, j<x+1 → C j=lC x j := by
      intro j l
      change threeTail 1 (x-4) 1 j=_
      rw [threeL (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have pre : EqP D.A C (x-2) := by
      intro j l
      rw [L j (by omega),LC j (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have ac : D.A ≺ C := by
      refine ⟨x-2,pre,?_,?_⟩
      · rw [L _ (by omega),LC _ (by omega),lC,decide_eq_true (by omega),decide_eq_false (by omega)];decide
      rw [show x-2+1=2+(x-3) by omega,par _ (by omega)]
      exact decide_eq_false (by omega)
    have gc : D.G ≼ C := fun t => q.gap C pc bc ac t
    obtain ⟨j,hj,ne,same⟩ := ed
    have F : First D.A D.G j := first_of_le q.lt.le (fun i l => (same i (by omega) (by omega)).symm) (Ne.symm ne)
    have ev' := F.even
    have j0 : j≠0 := by rintro rfl;simp [P,A0] at ev'
    have jx : j≠x := by rintro rfl;rw [D.ao] at ev';contradiction
    have j1 : j≠1 := by
      rintro rfl;rw [show 1+1=2+0 from rfl,par 0 (by omega)] at ev';contradiction
    have js : (j-1)%2≠0 := by
      rw [show j+1=2+(j-1) by omega,par _ (by omega)] at ev'
      exact of_decide_eq_false ev'
    have jj : j=x-2 := by
      apply Classical.byContradiction;intro nj
      have lt : j<x-2 := by omega
      apply gc
      refine ⟨j,fun i l => ((pre i (by omega)).symm.trans (F.eq i l)),?_,?_⟩
      · rw [←pre j lt];exact F.ne
      rw [←(pre.sub (show j+1≤x-2 by omega)).par];exact ev'
    subst jj
    intro i l
    by_cases e : i=x-2
    · subst e
      have := F.ne
      rw [L _ (by omega),decide_eq_true (by omega)] at this
      rw [lC,decide_eq_false (by omega)]
      revert this;cases D.G (x-2) <;> decide
    rw [same i l e,L i l]
    exact decide_eq_decide.mpr (by omega)
  exact reg.2.2.2

/-! ## Words made of three blocks -/
/-- a word of period 3(x+1) with prescribed blocks -/
structure Blk (x : Nat) (w p q r : W) : Prop where
  per : Per w ((x+1)*(2+1))
  b0 : EqP w p (x+1)
  b1 : EqP (R w (x+1)) q (x+1)
  b2 : EqP (R w (x+1+(x+1))) r (x+1)

theorem Blk.at {p q r : W} (b : Blk x w p q r) {i : Nat} (l : i<(x+1)*(2+1)) :
    w i=if i<x+1 then p i else if i<x+1+(x+1) then q (i-(x+1)) else r (i-(x+1+(x+1))) := by
  by_cases a : i<x+1
  · rw [if_pos a];exact b.b0 i a
  rw [if_neg a]
  by_cases c : i<x+1+(x+1)
  · rw [if_pos c]
    have := b.b1 (i-(x+1)) (by omega)
    rwa [R,Nat.add_sub_of_le (by omega)] at this
  rw [if_neg c]
  have := b.b2 (i-(x+1+(x+1))) (by omega)
  rwa [R,Nat.add_sub_of_le (by omega)] at this

theorem Blk.eq {p q r u v : W} (b : Blk x u p q r) (c : Blk x v p q r) : u=v :=
  EqP.all (fun i l => (b.at l).trans (c.at l).symm) b.per c.per (by omega)

theorem Blk.of {D : Data x} {p q r : W} (per : Per w ((x+1)*(2+1))) (a : EqP w p (x+1))
    (b : EqP (R w ((x+1)*1)) q (x+1)) (c : EqP (R w ((x+1)*2)) r (x+1)) : Blk x w p q r := by
  have := D
  exact ⟨per,a,by rwa [Nat.mul_one] at b,by rwa [Nat.mul_two] at c⟩

variable {D : Data x} (ρ : Ring x D)
include ρ
theorem Ring.aux (s : W) : Blk x (D.aux 3 s) (lC x) (lA x (s 1)) (lA x (s 2)) := by
  refine Blk.of (D:=D) (periodic _) ((D.init s (by decide)).tr ρ.G) ?_ ?_
  · have := D.seq s (show 1<3 by decide)
    simp only [Data.blk,ρ.H,ite_self,if_neg (show (1:Nat)≠0 by decide)] at this
    exact this.tr (ρ.A _)
  have := D.seq s (show 2<3 by decide)
  simp only [Data.blk,ρ.H,ite_self,if_neg (show (2:Nat)≠0 by decide)] at this
  exact this.tr (ρ.A _)

theorem Ring.tail (b : Bool) : Blk x (D.tailW 2 b) (lA x false) (lA x true) (lA x b) := by
  have p : Per (D.tailW 2 b) ((x+1)*(2+1)) := by unfold Data.tailW Data.term;exact periodic _
  refine Blk.of (D:=D) p ((D.tfirst 2 b).tr (ρ.A false)) ?_ ?_
  · have := D.lastBlock 2 1 b (by decide)
    simp only [Data.finalMask,if_neg (show (1:Nat)≠0 by decide),if_neg (show (1:Nat)≠2 by decide)] at this
    exact this.tr (ρ.A _)
  have := D.lastBlock 2 2 b (by decide)
  simp only [Data.finalMask,if_neg (show (2:Nat)≠0 by decide),if_true] at this
  exact this.tr (ρ.A _)

theorem Ring.cube (b : Bool) : Blk x (alt x D.A b) (lA x b) (lA x b) (lA x b) := by
  have p := (D.altRoot b).2.1
  have e : ∀ k, R (alt x D.A b) ((x+1)*k)=alt x D.A b := fun k => introPar p k
  refine Blk.of (D:=D) (p.extend (Nat.dvd_mul_right _ _)) (ρ.A b) ?_ ?_
  · rw [e];exact ρ.A b
  rw [e];exact ρ.A b
omit ρ

/-! ## The same words as run lists -/
/-- `BBB` and the deleted word of weight n-2 after it -/
def wBBB (x : Nat) : List Nat := [1,x,1,x,1,x]
def wTop (x : Nat) : List Nat := [1,x,1,2*x+1]
def wAAA (x : Nat) : List Nat := [1,x-2,1,1,1,x-2,1,1,1,x-2,1,1]
def wABB (x : Nat) : List Nat := [1,x-2,1,1,1,x,1,x]

theorem czBlock {X : List Nat} {f : W} {k : Nat} (kn : k+(x+1)≤(x+1)*(2+1))
    (e : ∀ j, j<x+1 → ((k+j=0 ∨ ones X (k+j-1)) ↔ f j=true)) :
    EqP (R (cz ((x+1)*(2+1)) X) k) f (x+1) := by
  intro j l
  exact Bool.eq_iff_iff.mpr ((cz_ones (by omega)).trans (e j l))

macro "blockwise" : tactic => `(tactic| (
  refine ⟨cz_per _ _,(r0 (cz _ _)) ▸ czBlock (k:=0) (by omega) ?_,czBlock (by omega) ?_,czBlock (by omega) ?_⟩ <;>
  intro j l <;>
  simp only [wABA,wCBA,wCAA,wCAB,wCBB,wBBB,wAAA,wABB,ones,lC,lA,decide_eq_true_eq,
    reduceCtorEq,false_or,true_or,and_true,or_false] <;> omega))

section
variable (h : 6≤x)
include h
theorem czCAA : Blk x (cz ((x+1)*(2+1)) (wCAA x)) (lC x) (lA x false) (lA x false) := by blockwise
theorem czCAB : Blk x (cz ((x+1)*(2+1)) (wCAB x)) (lC x) (lA x false) (lA x true) := by blockwise
theorem czCBA : Blk x (cz ((x+1)*(2+1)) (wCBA x)) (lC x) (lA x true) (lA x false) := by blockwise
theorem czCBB : Blk x (cz ((x+1)*(2+1)) (wCBB x)) (lC x) (lA x true) (lA x true) := by blockwise
theorem czABA : Blk x (cz ((x+1)*(2+1)) (wABA x)) (lA x false) (lA x true) (lA x false) := by blockwise
theorem czABB : Blk x (cz ((x+1)*(2+1)) (wABB x)) (lA x false) (lA x true) (lA x true) := by blockwise
theorem czAAA : Blk x (cz ((x+1)*(2+1)) (wAAA x)) (lA x false) (lA x false) (lA x false) := by blockwise
theorem czBBB : Blk x (cz ((x+1)*(2+1)) (wBBB x)) (lA x true) (lA x true) (lA x true) := by blockwise
end
end Opus05

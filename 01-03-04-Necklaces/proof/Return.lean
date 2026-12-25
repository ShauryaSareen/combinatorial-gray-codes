import Tight
open Flux
namespace Reserve
variable {V : Type} {A B : List V} {U F R : List (Arc V)} {G : V → V → Prop}
    {D : Int} {W : Cut V → Int}

def residual (U F : List (Arc V)) := U ++ F.map Prod.swap

theorem flipCap (p : Cut V) (F : List (Arc V)) :
    cap p (F.map Prod.swap)=cap (neg p) F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    have t : step p e.swap=step (neg p) e := by
      cases h : p e.1 <;> cases j : p e.2 <;> simp [step,neg,h,j]
    rw [List.map_cons,cap,cap,t,ih]

theorem residualCount (p : Cut V) (U : List (Arc V)) (f : Factor A B G F) :
    cap p (residual U F)=cap p (U++F)-2*diff A B p := by
  have h := (netDef p F).2
  rw [permTotal _ f.2.1,permTotal _ f.2.2.1,totalAppend,totalAppend,(netDef p F).1] at h
  rw [residual,capApp,capApp,flipCap,diff];omega

theorem robust (h : FlowCuts A B (U++F) D W)
    (small : ∀ p, 0<cap p (U++F) → 3*W p<D*cap p (U++F))
    (f : Factor A B G F) (p : Cut V) (incoming : 0<cap (neg p) (residual U F)) :
    2≤cap p (residual U F) := by
  rw [residualCount p U f]
  rw [residualCount (neg p) U f] at incoming
  have pos := h.pos
  have l := h.balance p
  have r := h.nonneg (neg p)
  have k := h.small p
  have z := (capBound p (U++F)).1
  have eq : diff A B (neg p)= -diff A B p := by
    have d := h.balance (neg p)
    rw [show neg (neg p)=p by funext;simp [neg]] at d
    apply Int.eq_of_mul_eq_mul_left (show D≠0 by omega)
    rw [Int.mul_neg];omega
  by_cases m : diff A B p<0
  · omega
  by_cases e : diff A B p=0
  · have g := h.crossing p e (by omega)
    rw [e,Int.mul_zero] at l
    by_cases u : cap p (U++F)≤1
    · have := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt pos)
      rw [Int.mul_one] at this;omega
    omega
  have v := Int.mul_le_mul_of_nonneg_left (show 1≤diff A B p by omega) (Int.le_of_lt pos)
  rw [Int.mul_one] at v
  have t : 0<cap p (U++F) := by
    by_cases q : cap p (U++F)=0
    · rw [q,Int.mul_zero] at k;omega
    omega
  have j := small p t
  by_cases u : cap p (U++F)≤2*diff A B p+1
  · have := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt pos)
    rw [Int.mul_add,Int.mul_one,Int.mul_left_comm D 2] at this;omega
  omega

inductive Reach (R : List (Arc V)) (x : V) : V → Prop where
| here : Reach R x x
| next {a b : V} : Reach R x a → (a,b) ∈ R → Reach R x b

theorem unusedCut {p : Cut V} (cl : ∀ e ∈ R, p e.1=true → p e.2=true) :
    cap p R=0 := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    have g := cl e List.mem_cons_self
    have z : step p e=0 := by
      cases u : p e.1 <;> cases v : p e.2 <;> simp [step,u,v] at g ⊢
    rw [cap,z,ih (fun a m => cl _ (List.mem_cons_of_mem _ m)),Int.zero_add]

theorem returnPath (h : FlowCuts A B (U++F) D W)
    (small : ∀ p, 0<cap p (U++F) → 3*W p<D*cap p (U++F))
    (f : Factor A B G F) {a b : V} {e : Arc V}
    (del : (e::R).Perm (residual U F)) (edge : (a,b) ∈ residual U F) :
    Reach R b a := by
  classical
  apply Classical.byContradiction
  intro bad
  let p : Cut V := fun v => decide (Reach R b v)
  have pa : p a=false := by simp [p,bad]
  have pb : p b=true := decide_eq_true Reach.here
  have j := List.perm_cons_erase edge
  have m : 0<cap (neg p) (residual U F) := by
    rw [capPerm j,cap]
    have := (capBound (neg p) ((residual U F).erase (a,b))).1
    simp only [step,neg,pa,pb,Bool.not_false,Bool.not_true,Bool.and_self,if_true]
    omega
  have q := robust h small f p m
  have c : cap p R=0 := by
    apply unusedCut
    intro z d u
    exact decide_eq_true (Reach.next (of_decide_eq_true u) d)
  rw [←capPerm del,cap,c,step] at q
  split at q <;> omega
end Reserve

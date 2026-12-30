import Exist
import Return
open Flux
namespace Merge
open Classical
variable {V : Type} {A B : List V} {F R X Y T : List (Arc V)} {e f : Arc V}

def Tied (R : List (Arc V)) (e : Arc V) :=
  ∀ p : V → Prop, Closed p R → (p e.1 ↔ p e.2)

noncomputable def rk : List (Arc V) → Nat
| [] => 0
| e::R => if Tied R e then rk R else rk R + 1

theorem tiedMono (h : Tied R e) (s : R ⊆ T) : Tied T e :=
  fun p c => h p (fun x m => c x (s m))

theorem tiedMem (m : e∈R) : Tied R e := fun _ c => c e m

theorem exchange (h : Tied (f::R) e) (g : ¬ Tied R e) : Tied (e::R) f := by
  intro p c
  apply Classical.byContradiction
  intro d
  have cf : Closed p R := fun x m => c x (List.mem_cons_of_mem _ m)
  have ce := c _ List.mem_cons_self
  apply g
  intro q t
  by_cases b : q f.1 ↔ q f.2
  · exact h q (closedCons.mpr ⟨b,t⟩)
  let u := fun v => p v ↔ q v
  have j : Closed u (f::R) := by
    apply closedCons.mpr
    constructor
    · unfold u;grind
    intro x m
    simp [u,cf x m,t x m]
  have z := h u j
  simp only [u,ce] at z
  grind

theorem tiedExtra (h : Tied R e) : Tied (f::R) e :=
  tiedMono h (fun {_} m => List.mem_cons_of_mem _ m)

theorem tiedRedundant (h : Tied R f) : Tied (f::R) e ↔ Tied R e :=
  ⟨fun k p c => k p (closedCons.mpr ⟨h p c,c⟩),tiedExtra⟩

theorem rk_perm (g : F.Perm R) : rk F=rk R := by
  induction g with
  | nil => rfl
  | cons a p ih =>
    rw [rk,rk,ih]
    have h : ∀ {L K : List (Arc V)}, L.Perm K → (Tied L a ↔ Tied K a) :=
      fun {_ _} v => ⟨fun u => tiedMono u v.subset,fun u => tiedMono u v.symm.subset⟩
    rw [h p]
  | swap a b l =>
    simp only [rk]
    by_cases x : Tied l a
    · simp only [tiedRedundant x,if_pos x,if_pos (tiedExtra x)]
    by_cases y : Tied l b
    · simp only [tiedRedundant y,if_pos y,if_pos (tiedExtra y)]
    have eq : Tied (a::l) b ↔ Tied (b::l) a :=
      ⟨fun h => exchange h y, fun h => exchange h x⟩
    simp only [eq,if_neg x,if_neg y]
  | trans _ _ ih jh => exact ih.trans jh

theorem rk_bound (F : List (Arc V)) : rk F≤F.length := by
  induction F with
  | nil => simp [rk]
  | cons a F ih => rw [rk,List.length_cons];split <;> omega

theorem gain (X : List (Arc V)) (s : R ⊆ T) :
    rk (X++T)+rk R ≤ rk (X++R)+rk T := by
  induction X with
  | nil => simp [Nat.add_comm]
  | cons e X ih =>
    simp only [List.cons_append,rk]
    by_cases h : Tied (X++R) e
    · have m : Tied (X++T) e := tiedMono h (by
        intro a u;exact List.mem_append.mpr ((List.mem_append.mp u).imp_right (fun j => s j)))
      rw [if_pos h,if_pos m];exact ih
    rw [if_neg h];split <;> omega

theorem rankCost (X R : List (Arc V)) : rk (X++R)≤X.length+rk R := by
  have := gain X (show [] ⊆ R from List.nil_subset _)
  rw [List.append_nil] at this
  have := rk_bound X
  omega


theorem rkZero (h : ∀ e∈X, Tied R e) : rk (X++R)=rk R := by
  induction X with
  | nil => rfl
  | cons e X ih =>
    have m := tiedMono (h e List.mem_cons_self) (show R ⊆ X++R from List.subset_append_right _ _)
    rw [List.cons_append,rk,if_pos m,ih (fun a u => h a (List.mem_cons_of_mem _ u))]

theorem rkMono (s : R ⊆ T) : rk R≤rk T := by
  have h : ∀ Z : List (Arc V), rk R≤rk (Z++R) := by
    intro Z;induction Z with
    | nil => exact Nat.le_refl _
    | cons e Z ih => rw [List.cons_append,rk];split <;> omega
  have g := h T
  rwa [rk_perm (List.perm_append_comm),rkZero (fun _ m => tiedMem (s m))] at g

theorem forkBound (R X Y : List (Arc V)) :
    rk (Y++X++R)+rk R ≤ rk (Y++R)+rk (X++R) := by
  rw [List.append_assoc]
  exact gain Y (List.subset_append_right _ _)

theorem netEven (h : Twice A B F) (p : Reserve.Cut V) :
    Reserve.net p F = 2*Reserve.diff A B p := by
  rw [(Reserve.netDef p F).2,permTotal _ h.1,permTotal _ h.2,totalAppend,totalAppend,Reserve.diff]
  omega

/-- One occurrence per touched component can be spared in the deletion cost. -/
def Separate (F Z : List (Arc V)) := ∀ e∈Z, ∃ q : V → Prop,
  Closed q F ∧ q e.1 ∧ ∀ f∈Z, f≠e → ¬q f.1

theorem retain {Z : List (Arc V)} (nd : Z.Nodup) (h : Twice A B (Z++R))
    (sep : Separate (Z++R) Z) :
    rk (Z++R)=rk R := by
  apply rkZero
  intro e m p cp
  obtain ⟨q,cq,qe,other⟩ := sep _ m
  let u : Reserve.Cut V := fun a => decide (p a ∧ q a)
  have z := netEven h u
  have perm : (Z++R).Perm (e::(Z.erase e++R)) :=
    (List.perm_cons_erase m).append_right R
  have d : ∀ a ∈ Z.erase e++R, u a.1=u a.2 := by
    intro a g
    have j := cq a (by
      rcases List.mem_append.mp g with v|v
      · exact List.mem_append.mpr (.inl (List.erase_subset v))
      · exact List.mem_append.mpr (.inr v))
    rcases List.mem_append.mp g with v|v
    · have ne : a≠e := by
        intro w;subst a
        exact (List.nodup_cons.mp ((List.perm_cons_erase m).nodup_iff.mp nd)).1 v
      have t := other _ (List.erase_subset v) ne
      simp [u,←j,t]
    simp [u,cp a v,j]
  have zero : ∀ W : List (Arc V), W ⊆ Z.erase e++R → Reserve.net u W=0 := by
    intro W
    induction W with
    | nil => intro;rfl
    | cons a W ih =>
      intro s
      rw [Reserve.net,ih (fun b v => s (List.mem_cons_of_mem _ v))]
      simp [Reserve.change,Reserve.val,d a (s List.mem_cons_self)]
  have b := (Reserve.netDef u (Z++R)).2
  rw [permTotal _ (perm.map Prod.fst),permTotal _ (perm.map Prod.snd),
    ←(Reserve.netDef u (e::(Z.erase e++R))).2,Reserve.net,zero _ (List.Subset.refl _)] at b
  have j := (cq e (List.mem_append.mpr (.inl m))).mp qe
  simp only [Reserve.change,Reserve.val,u,decide_eq_true_eq,qe,j,and_true] at b
  by_cases x : p e.1 <;> by_cases y : p e.2 <;> rw [z] at b <;> simp [x,y] at b ⊢ <;> omega

def Best (A B : List V) (G : V → V → Prop) (F : List (Arc V)) :=
  Factor A B G F ∧ ∀ T, Factor A B G T → rk T ≤ rk F

theorem bestExists {G : V → V → Prop} (f : Factor A B G F) :
    ∃ T, Best A B G T := by
  have bd (L : List (Arc V)) (h : Factor A B G L) : rk L≤(A++A).length := by
    have t := h.2.1.length_eq
    rw [List.length_map] at t
    exact Nat.le_trans (rk_bound L) (Nat.le_of_eq t)
  induction u : (A++A).length-rk F using Nat.strongRecOn generalizing F with
  | ind n ih =>
    by_cases k : ∀ T, Factor A B G T → rk T≤rk F
    · exact ⟨_,f,k⟩
    obtain ⟨T,b⟩ := Classical.not_forall.mp k
    have a : Factor A B G T := Classical.byContradiction (fun x => b (fun y => (x y).elim))
    have := bd T a
    have := Nat.lt_of_not_ge (fun h => b (fun _ => h))
    exact ih _ (by omega : (A++A).length-rk T<n) a rfl

/-- In an optimum, the number of independent new connections cannot
exceed the number of repeated cuts beyond the first in each old cycle. -/
theorem budget {G : V → V → Prop} {Z : List (Arc V)}
    (best : Best A B G F) (perm : F.Perm (Z++X++R)) (sep : Separate F Z)
    (next : Factor A B G (Y++R)) :
    rk (Y++F) ≤ rk F + X.length := by
  have q := best.1
  have b : Twice A B (Z++(X++R)) := by
    rw [←List.append_assoc]
    exact ⟨(perm.symm.map _).trans q.2.1,(perm.symm.map _).trans q.2.2.1⟩
  rw [List.append_assoc] at perm
  have nd : Z.Nodup := (List.nodup_append.mp (perm.nodup_iff.mp q.1)).1
  have t : Separate (Z++(X++R)) Z := by
    intro e m
    obtain ⟨p,u,v,w⟩ := sep e m
    exact ⟨p,fun a g => u a (perm.symm.subset g),v,w⟩
  have v := retain nd b t
  have z := gain Y (List.subset_append_right (Z++X) R)
  rw [List.append_assoc] at z
  have d := rk_perm perm
  have e := best.2 _ next
  have := rankCost X R
  rw [rk_perm (perm.append_left Y)]
  omega
end Merge

import Optimal
open Flux DD BandFlow
namespace Merge
variable {V : Type} {R T X Y F : List (Arc V)} {S : V → Prop} {a b c d : V}

theorem transTie (h : Tied R (a,b)) (g : Tied R (b,c)) : Tied R (a,c) :=
  fun _ u => (h _ u).trans (g _ u)
theorem revTie (h : Tied R (a,b)) : Tied R (b,a) := fun _ u => (h _ u).symm
theorem tieSelf (a : V) (R : List (Arc V)) : Tied R (a,a) := fun _ _ => Iff.rfl

theorem stepTie : Tied ((a,b)::R) (c,d) ↔
    Tied R (c,d) ∨ Tied R (c,a) ∧ Tied R (b,d) ∨ Tied R (c,b) ∧ Tied R (a,d) := by
  constructor
  · intro e
    have u : Closed (fun x => Tied R (c,x)) R := fun ⟨x,y⟩ m =>
      ⟨fun j => transTie j (tiedMem m),fun j => transTie j (revTie (tiedMem m))⟩
    by_cases j : Tied R (c,a) ↔ Tied R (c,b)
    · exact .inl ((e _ (closedCons.mpr ⟨j,u⟩)).mp (tieSelf c R))
    have v (x : V) : Closed (fun y => Tied R (c,y) ∨ Tied R (x,y)) R := by
      intro t m
      exact or_congr (u _ m) ⟨fun i => transTie i (tiedMem m),fun i => transTie i (revTie (tiedMem m))⟩
    by_cases k : Tied R (c,a)
    · have t := e _ (closedCons.mpr ⟨iff_of_true (.inl k) (.inr (tieSelf b R)),v b⟩)
      exact (t.mp (.inl (tieSelf c R))).imp_right fun m => .inl ⟨k,m⟩
    have l : Tied R (c,b) := Classical.byContradiction (fun w => j (iff_of_false k w))
    have t := e _ (closedCons.mpr ⟨iff_of_true (.inr (tieSelf a R)) (.inl l),v a⟩)
    exact (t.mp (.inl (tieSelf c R))).imp_right fun m => .inr ⟨l,m⟩
  intro u
  have q : Tied ((a,b)::R) (a,b) := tiedMem List.mem_cons_self
  rcases u with z|⟨x,y⟩|⟨x,y⟩
  · exact tiedExtra z
  · exact transTie (tiedExtra x) (transTie q (tiedExtra y))
  exact transTie (tiedExtra x) (transTie (revTie q) (tiedExtra y))

def Same (S : V → Prop) (R T : List (Arc V)) :=
  ∀ a b,S a → S b → (Tied R (a,b) ↔ Tied T (a,b))
def Inside (S : V → Prop) (X : List (Arc V)) := ∀ e∈X,S e.1 ∧ S e.2

theorem compressed (eq : Same S R T) (u : Inside S X) :
    Same S (X++R) (X++T) ∧ rk (X++R)+rk T=rk (X++T)+rk R := by
  induction X with
  | nil => exact ⟨eq,Nat.add_comm _ _⟩
  | cons e X ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb⟩ := u _ List.mem_cons_self
    obtain ⟨v,w⟩ := ih (fun _ m => u _ (List.mem_cons_of_mem _ m))
    simp only [List.cons_append]
    constructor
    · intro c d hc hd
      rw [stepTie,stepTie,v _ _ hc hd,v _ _ hc ha,v _ _ hb hd,v _ _ hc hb,v _ _ ha hd]
    rw [rk,rk,v _ _ ha hb];split <;> omega

theorem exactGain (eq : Same S R T) (u : Inside S X) (v : Inside S Y) :
    rk (X++R)<rk (Y++R) ↔ rk (X++T)<rk (Y++T) := by
  have := (compressed eq u).2
  have := (compressed eq v).2
  omega

theorem noGain {A B : List V} {G : V → V → Prop}
    (b : Best A B G F) (p : F.Perm (X++R)) (g : Factor A B G (Y++R))
    (eq : Same S R T) (u : Inside S X) (v : Inside S Y) :
    rk (Y++T) ≤ rk (X++T) := by
  apply Nat.le_of_not_gt
  change ¬rk (X++T)<rk (Y++T)
  rw [←exactGain eq u v,←rk_perm p]
  exact Nat.not_lt_of_ge (b.2 _ g)
end Merge

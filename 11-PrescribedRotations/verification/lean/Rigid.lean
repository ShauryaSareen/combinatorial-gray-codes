import Locked
namespace Flux
variable {V : Type} {R T K : List (Arc V)} {S : List V} {G : V → V → Prop}
def Rigid (G : V → V → Prop) (F : List (Arc V)) :=
  ∀ a b c d, (a,b)∈F → (c,d)∈F → G a d → G c b → a=c ∨ b=d

theorem Board.noNew (h : Board R T) (f : Rigid G (R++K))
    (ok : ∀ e∈T, G e.1 e.2) : T ⊆ R := by
  induction h with
  | fixed => exact List.Subset.refl _
  | @add a b c d R T _ ih =>
    have sub : T ⊆ (a,b)::(c,d)::(a,d)::(c,b)::T :=
      fun {_} m => .tail _ (.tail _ (.tail _ (.tail _ m)))
    have t := ih (fun x y z w l r => f x y z w (.tail _ (.tail _ l)) (.tail _ (.tail _ r)))
      (fun e m => ok e (sub m))
    have u : a=c ∨ b=d := f a b c d (by simp) (by simp)
      (ok (a,d) (by simp)) (ok (c,b) (by simp))
    intro e m
    simp only [List.mem_cons] at m ⊢
    rcases m with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases u with rfl|rfl <;> simp [h]
    · rcases u with rfl|rfl <;> simp [h]
    exact .inr (.inr (t h))

theorem Board.blocked (h : Board R T) (f : Rigid G (R++K))
    (ok : ∀ e∈T, G e.1 e.2) (bad : ¬Joined S (R++K)) : ¬Joined S (T++K) := by
  intro j
  apply bad
  intro p c
  apply j p
  intro e m
  exact c e (List.mem_append.mpr ((List.mem_append.mp m).imp_left (fun l => h.noNew f ok l)))
end Flux
#print axioms Flux.Board.blocked

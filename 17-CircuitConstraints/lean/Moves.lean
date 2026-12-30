import Std
namespace Switches
variable {I : Type}
abbrev Setting (I : Type) := I → Bool
def dist (L : List I) (s t : Setting I) :=
  (L.map (fun i => if s i = t i then 0 else 1)).sum
def Between (s u t : Setting I) := ∀ i, u i = s i ∨ u i = t i
def Minimal (ok : Setting I → Prop) (s u : Setting I) :=
  ok s ∧ ok u ∧ s ≠ u ∧ ∀ v, ok v → Between s v u → v = s ∨ v = u

theorem triangleEq (L : List I) {s u t : Setting I} (h : Between s u t) :
    dist L s t = dist L s u + dist L u t := by
  unfold dist
  induction L with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have e : (if s i = t i then 0 else 1) =
        (if s i = u i then 0 else 1) + (if u i = t i then 0 else 1) := by
      rcases h i with eq|eq <;> simp [eq]
    omega

theorem positive (L : List I) (full : ∀ i, i ∈ L) {s t : Setting I} (ne : s ≠ t) :
    0 < dist L s t := by
  suffices aux : ∀ l : List I, dist l s t = 0 → ∀ i ∈ l, s i = t i by
    exact Nat.pos_of_ne_zero fun e => ne (funext fun i => aux L e i (full i))
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro e i hi
    unfold dist at e
    rw [List.map_cons,List.sum_cons] at e
    rcases List.mem_cons.mp hi with rfl|m
    · split at e <;> first | assumption | omega
    · exact ih (Nat.eq_zero_of_le_zero (by unfold dist;omega)) i m

theorem extraction (ok : Setting I → Prop) (L : List I) (full : ∀ i, i ∈ L)
    {s t : Setting I} (hs : ok s) (ht : ok t) (ne : s ≠ t) :
    ∃ u, Minimal ok s u ∧ Between s u t := by
  generalize e : dist L s t = n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases h : ∃ v, ok v ∧ Between s v t ∧ v ≠ s ∧ v ≠ t
    · obtain ⟨v,hv,b,vs,vt⟩ := h
      have d := triangleEq L b
      have p := positive L full vt
      obtain ⟨u,m,c⟩ := ih (dist L s v) (by omega) hv (Ne.symm vs) rfl
      refine ⟨u,m,fun i => ?_⟩
      rcases c i with x|x
      · exact .inl x
      · rw [x];exact b i
    · refine ⟨t,⟨hs,ht,ne,fun v a b => ?_⟩, fun _ => .inr rfl⟩
      exact Classical.byContradiction fun e =>
        h ⟨v,a,b,fun q => e (.inl q),fun q => e (.inr q)⟩

/-- At a step each changed bit takes its terminal value. No bit already
at its terminal value can move. -/
inductive Journey (ok : Setting I → Prop) (L : List I) (K : Nat) :
    Setting I → Setting I → Prop
  | stop {s} : ok s → Journey ok L K s s
  | step {s u t} : Minimal ok s u → Between s u t → dist L s u ≤ K →
      Journey ok L K u t → Journey ok L K s t

theorem connect (ok : Setting I → Prop) (L : List I) (full : ∀ i, i ∈ L)
    (K : Nat) (bound : ∀ s u, Minimal ok s u → dist L s u ≤ K)
    {s t : Setting I} (hs : ok s) (ht : ok t) : Journey ok L K s t := by
  generalize e : dist L s t = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases eq : s=t
    · subst t;exact .stop hs
    obtain ⟨u,m,b⟩ := extraction ok L full hs ht eq
    have := positive L full m.2.2.1
    have := triangleEq L b
    exact .step m b (bound _ _ m) (ih (dist L u t) (by omega) m.2.1 rfl)

theorem gap {ok : Setting I → Prop} {L : List I} {K : Nat}
    (W : Setting I → Int) (lip : ∀ s t, W t - W s ≤ (dist L s t : Int))
    (a b : Int) (empty : ∀ s, ok s → W s ≤ a ∨ b ≤ W s)
    {s t : Setting I} (route : Journey ok L K s t) (lo : W s ≤ a) (hi : b ≤ W t) :
    b-a ≤ (K : Int) := by
  induction route with
  | stop => omega
  | @step s u t m _ _ _ ih =>
    rcases empty u m.2.1 with h|h
    · exact ih h hi
    · have := lip s u
      omega
end Switches
#print axioms Switches.connect
#print axioms Switches.gap

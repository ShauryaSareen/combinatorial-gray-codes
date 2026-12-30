import Dyadic
import SeparationOdd
/-!
Actual lifts of one fixed ordered list of orbits. Left rotation by d sends
the SET of occupied positions to its translate by -d. The start can be
rotated arbitrarily. A tag 0 is permitted on an ordinary edge.
-/
open DD OddOrbit
namespace BandSwitch
variable {n : Nat} {hn : 0<n} {x y z : Word n} {D : List Nat} {L : List (Word n)}

def Options (hn : 0<n) (x y : Word n) (d : Nat) :=
  ∃ b, Step hn x (rot hn y b) ∧ Step hn x (rot hn y (b+d))

theorem unmarked (edge : OrbAdj hn x y) : Options hn x y 0 := by
  obtain ⟨t,h⟩ := align edge 0
  rw [rot_nil] at h
  have g := (Check.oneEdge n).2 h
  exact ⟨t,g,g⟩

/-- L is the full tail, including the final vertex. -/
inductive Tagged (hn : 0<n) : Word n → Word n → List (Word n) → List Nat → Prop
  | stop (x : Word n) : Tagged hn x x [] []
  | next {x y z L D d} : Options hn x y d → Tagged hn y z L D →
      Tagged hn x z (y::L) (d::D)

def Lifted (hn : 0<n) (a b : Word n) (L : List (Word n)) :=
  ∃ M : List (Word n), M.map (rep hn) = L.map (rep hn) ∧
    Walk (fun x y => hamming hn x y = 1) (a::M) ∧
    (a::M).getLast? = some b

theorem addStep {a b c : Word n} (edge : Step hn a b)
    (eq : rep hn b = rep hn y) (h : Lifted hn b c L) :
    Lifted hn a c (y::L) := by
  obtain ⟨M,m,p,q⟩ := h
  refine ⟨b::M,by simp [eq,m],?_,?_⟩
  · intro u v P S e
    cases P with
    | nil =>
      simp at e
      rw [←e.1,←e.2.1]
      exact Edge.one edge
    | cons w P => exact p u v P S (List.cons.inj e).2
  exact q

/-- One base offset works simultaneously for every start and every subset. -/
theorem allOffsets (trace : Tagged hn x z L D) :
    ∃ b, ∀ s t, Picks D t →
      Lifted hn (rot hn x s) (rot hn z (s+b+t)) L := by
  induction trace with
  | stop x =>
    refine ⟨0,?_⟩
    intro s t h
    rw [Picks] at h
    subst t
    refine ⟨[],rfl,?_,rfl⟩
    intro u v P S e
    have := congrArg List.length e
    simp at this; omega
  | @next x y z L D d opt _ ih =>
    obtain ⟨b,e,f⟩ := opt
    obtain ⟨k,ih⟩ := ih
    refine ⟨b+k,?_⟩
    intro s t h
    rw [Picks] at h
    rcases h with h|⟨u,h,eu⟩
    · have g := e.spin s
      rw [rot_add] at g
      apply addStep g (rep_rot _)
      rw [show s+(b+k)+t=b+s+k+t by omega]
      exact ih _ t h
    have g := f.spin s
    rw [rot_add] at g
    apply addStep g (rep_rot _)
    rw [show s+(b+k)+t=b+d+s+k+u by omega]
    exact ih _ u h

/-- Closing shifts for every start rotation, with no assumption that
the starting word or any intermediate word has full period. -/
def Universal (hn : 0<n) (x : Word n) (L : List (Word n)) :=
  ∀ s r, Lifted hn (rot hn x s) (rot hn (rot hn x s) r) (L++[x])

theorem universal_of_tags (trace : Tagged hn x x (L++[x]) D)
    (cover : ∀ t, t<n → Picks D t) : Universal hn x L := by
  obtain ⟨b,h⟩ := allOffsets trace
  intro s r
  let t := (n-b%n+r)%n
  have eq : (s+b+t)%n=(s+r)%n := by
    unfold t
    rw [Nat.add_mod_mod,Nat.add_assoc,Nat.add_comm s,Nat.add_assoc b (n-b%n+r) s,←Nat.mod_add_mod b n]
    have := Nat.mod_lt b hn
    rw [show b%n+(n-b%n+r+s)=n+(r+s) by omega,
        Nat.add_mod_left,Nat.add_comm]
  rw [rot_add,←rot_red (s+r),←eq,rot_red]
  exact h s t (cover t (Nat.mod_lt _ hn))

/-- The switches may appear in any order, interspersed with ordinary edges. -/
theorem universal_dyadic (large : 17 ≤ n) (odd : n%2=1)
    (trace : Tagged hn x x (L++[x]) D)
    (supply : ∃ E, (choices n ++ E).Perm D) : Universal hn x L := by
  apply universal_of_tags trace
  obtain ⟨E,p⟩ := supply
  intro t h
  apply permPicks p
  have q := (optimalChoices large odd).2.2.2.2.2 t h
  suffices aux : ∀ ds u, Picks ds u → Picks (ds++E) u from aux _ _ q
  intro ds
  induction ds with
  | nil =>
    intro u hu
    rw [Picks] at hu
    subst u
    simp only [List.nil_append]
    clear p
    induction E with
    | nil => exact rfl
    | cons d E ih => rw [Picks]; exact .inl ih
  | cons d ds ih =>
    intro u hu
    rw [Picks] at hu
    rw [List.cons_append,Picks]
    rcases hu with hu|⟨v,g,e⟩
    · exact .inl (ih _ hu)
    exact .inr ⟨v,ih _ g,e⟩

end BandSwitch

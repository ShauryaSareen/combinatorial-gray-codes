import BandProfile
/-! Parity obstruction, valid for each cyclic tour in the necklace quotient. -/
open DD BandFlow BandProfile
namespace BandFault
variable {n : Nat} {hn : 0<n} {a b : Word n} {L : List (Word n)}

def rankCount (l : List (Word n)) (p : Nat) :=
  (l.filter (fun x => weight x % 2 == p)).length

private theorem count_arcs {A : Arcs n} (g : Legal hn A) :
    rankCount (A.map Prod.fst) 0 = rankCount (A.map Prod.snd) 1 := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    have w := wt_step (g e List.mem_cons_self)
    have h := ih (fun u hu => g u (.tail _ hu))
    unfold rankCount at h ⊢
    have c : (weight e.1 % 2 == 0) = (weight e.2 % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    simp only [List.map_cons, List.filter_cons, c]
    split <;> simp only [List.length_cons,h]

theorem parityNecessary (r : Route (OrbAdj hn) a L b) (edge : OrbAdj hn b a) :
    rankCount L 0 = rankCount L 1 := by
  obtain ⟨A,g,u,v⟩ := closed r edge
  have h := count_arcs g
  rw [u] at h
  exact h.trans (v.filter (fun x => weight x % 2 == 1)).length_eq
end BandFault

import Rows
/-!
The exact crossing recurrence for arbitrary directed tours, including
ones with deletions. The incidences are counted in the simple quotient.
-/
open DD BandFlow
namespace BandProfile
variable {n : Nat} {hn : 0<n} {a b : Word n} {L : List (Word n)}
abbrev Arcs (n : Nat) := List (Word n × Word n)
def Legal (hn : 0<n) (A : Arcs n) :=
  ∀ e ∈ A, OrbAdj hn e.1 e.2

theorem unpack (r : Route (OrbAdj hn) a L b) :
    ∃ A : Arcs n, Legal hn A ∧ A.map Prod.fst ++ [b]=L ∧ a :: A.map Prod.snd=L := by
  induction r with
  | one a => exact ⟨[],by simp [Legal],rfl,rfl⟩
  | @join a b c d l t _ e _ left right =>
    obtain ⟨A,i,j,k⟩ := left
    obtain ⟨B,u,v,w⟩ := right
    refine ⟨A++(b,c)::B,?_,?_,?_⟩
    · intro z h
      simp only [List.mem_append,List.mem_cons] at h
      rcases h with h|rfl|h
      · exact i z h
      · exact e
      exact u z h
    · rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append,v]
      rw [←j,List.append_assoc]
      rfl
    rw [List.map_append,List.map_cons,w,←List.cons_append,k]

theorem closed (r : Route (OrbAdj hn) a L b) (edge : OrbAdj hn b a) :
    ∃ A : Arcs n, Legal hn A ∧ A.map Prod.fst=L ∧ (A.map Prod.snd).Perm L := by
  obtain ⟨A,u,v,w⟩ := unpack r
  refine ⟨A++[(b,a)],?_,by rw [List.map_append];exact v,?_⟩
  · intro z h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact u z h
    exact edge
  rw [List.map_append,←w]; exact List.perm_append_comm

def V (L : List (Word n)) (i : Nat) :=
  (L.filter (fun x => weight x == i)).length

def C (A : Arcs n) (i : Nat) :=
  (A.filter (fun e => min (weight e.1) (weight e.2) == i)).length

theorem incidences {A : Arcs n} (g : Legal hn A) (i : Nat) :
    C A i + C A (i+1) = V (A.map Prod.fst) (i+1) + V (A.map Prod.snd) (i+1) := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    have z := wt_step (g e List.mem_cons_self)
    have t := ih (fun w h => g w (.tail _ h))
    unfold V C at *
    simp only [List.map_cons,List.filter_cons,beq_iff_eq]
    split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

def recurrence (L : List (Word n)) : Nat → Nat
  | 0 => 0
  | i+1 => 2*V L (i+1) - recurrence L i

/-- A tour of nonconstant necklaces determines the same interface totals
even if there are arbitrary repeated words or omitted internal ranks. -/
theorem profile (r : Route (OrbAdj hn) a L b) (edge : OrbAdj hn b a)
    (positive : ∀ x∈L, 0 < weight x) :
    ∃ A : Arcs n, Legal hn A ∧ A.map Prod.fst=L ∧ (A.map Prod.snd).Perm L ∧
      (∀ i, C A i + C A (i+1) = 2*V L (i+1)) ∧
      (∀ i, C A i = recurrence L i) := by
  obtain ⟨A,g,u,v⟩ := closed r edge
  have recu (i : Nat) : C A i + C A (i+1) = 2*V L (i+1) := by
    rw [incidences g,u]
    unfold V
    rw [(v.filter (fun x => weight x == i+1)).length_eq]
    omega
  refine ⟨A,g,u,v,recu,?_⟩
  intro i
  induction i with
  | zero =>
    unfold C
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro e m
    have h := positive _ (u ▸ List.mem_map_of_mem (f:=Prod.fst) m)
    have k := positive _ (v.subset (List.mem_map_of_mem (f:=Prod.snd) m))
    simp; omega
  | succ i ih =>
    rw [recurrence,←ih]
    have := recu i
    omega

end BandProfile

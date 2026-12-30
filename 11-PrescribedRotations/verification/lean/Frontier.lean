import Shortcut
import Attachment
import ForwardBlock
open DD Flux Merge Reserve
namespace Universal
variable {n r : Nat} {hn : 0<n}

def Blocked (hn : 0<n) (r : Nat) :=
    ∃ A B F q, Spans hn r (A++B) ∧
      (∀ a∈A, weight a%2=0) ∧ (∀ b∈B, weight b%2=1) ∧ Extremal A B (OrbAdj hn) F q ∧
      NonemptyOn (A++B) (fun x => ¬q x) ∧
      ∀ X R P,Attempt (OrbAdj hn) F q X R P →
        ∃ p,Sealed (X.map Prod.fst) (X.map Prod.snd) P p ∧
          0<diff (X.map Prod.fst) (X.map Prod.snd) p

theorem counterexample (lo : 5≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (no : ¬BandCycle hn r) : Blocked hn r := by
  obtain ⟨A,B,F,q,sp,ea,ob,ex,w⟩ := reduction lo odd lr hr no
  exact ⟨A,B,F,q,sp,ea,ob,ex,w,fun _ _ _ a => defect (nodup_map sp.1) ex a⟩

def LocalRepair (hn : 0<n) (r : Nat) :=
  ∀ A B F q, Spans hn r (A++B) →
    (∀ a∈A, weight a%2=0) → (∀ b∈B, weight b%2=1) → Extremal A B (OrbAdj hn) F q →
    NonemptyOn (A++B) (fun x => ¬q x) →
    ∃ X R P, Attempt (OrbAdj hn) F q X R P ∧ Fits (X.map Prod.fst) (X.map Prod.snd) P

/-- The last hypothesis remains open in general. -/
theorem if_repair (lo : 5≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (repair : LocalRepair hn r) : BandCycle hn r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,B,F,q,sp,ea,ob,ex,w,t⟩ := counterexample lo odd lr hr no
  obtain ⟨X,R,P,a,v⟩ := repair A B F q sp ea ob ex w
  obtain ⟨p,s,g⟩ := t X R P a
  exact Int.not_le_of_gt g (v p s)
/-- Either certificate suffices for each extremal configuration. -/
def Repair (hn : 0<n) (r : Nat) :=
  ∀ A B F q, Spans hn r (A++B) →
    (∀ a∈A, weight a%2=0) → (∀ b∈B, weight b%2=1) → Extremal A B (OrbAdj hn) F q →
    NonemptyOn (A++B) (fun x => ¬q x) →
    (∃ X R P, Attempt (OrbAdj hn) F q X R P ∧ Fits (X.map Prod.fst) (X.map Prod.snd) P) ∨
    (∃ T X a b, Opening A B (OrbAdj hn) F q T X a b ∧ Detour (OrbAdj hn) X a b)

theorem if_either (lo : 5≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (fix : Repair hn r) : BandCycle hn r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,B,F,q,sp,ea,ob,ex,w,t⟩ := counterexample lo odd lr hr no
  rcases fix A B F q sp ea ob ex w with ⟨X,R,P,a,v⟩|⟨T,X,a,b,h,d⟩
  · obtain ⟨p,s,g⟩ := t X R P a
    exact Int.not_le_of_gt g (v p s)
  exact noDetour (nodup_map sp.1) ex h d
end Universal
#check Universal.if_either
#print axioms Universal.if_either

#check Ladder.nonsingular
#check Ladder.inject
#check Ladder.allBands
#check Universal.reduction
#check Universal.twoIslands
#check Universal.obstruction
#check Universal.defect
#check Universal.counterexample
#check Universal.if_repair
#print axioms Ladder.nonsingular
#print axioms Ladder.inject
#print axioms Ladder.allBands
#print axioms Universal.reduction
#print axioms Universal.twoIslands
#print axioms Universal.obstruction
#print axioms Universal.defect
#print axioms Universal.counterexample
#print axioms Universal.if_repair

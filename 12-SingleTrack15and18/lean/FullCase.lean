import Cross
import NoOpp
import Partition
import Room
namespace Ex.Code
open Multiplier Mixed
variable (C : Code)

theorem slim {i j : Nat} (hi : i<18) (hj : j<18)
    (r : (C.a i+131058)%262116=C.a j%262116) : C.Thin := by
  intro t u x y z par
  obtain ⟨v,_,_,_,d,w⟩ := Pair.other C.bp C.pr C.cnt x
  rcases w u y z.symm with e|e
  · exact e.symm
  have un : u%4=v%4 := by rw [← Nat.mod_mod_of_dvd u (by decide : 4∣262116),e]
  have o : ∀ a b : Nat, a%2=b%2 → b%4≠a%4 → (a+2)%4=b%4 := by
    intro a b h n; omega
  exact False.elim (C.noOpp hi hj (down (by decide) r) x y z (o t u par (fun g => d (un.symm.trans g))))

theorem caseP (e : C.Eqn 262116 131058) : False := by
  classical
  have two : C.Two := C.partition (.inl rfl) rfl C.unP (C.headTri C.unP e)
    (C.stable (.inl rfl) C.unP e) (.inl rfl)
  have paired : ∃ k, k<18 ∧ C.mate 262116 131058 k := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨a,b,h⟩ := two
    -- Representatives need not be valid indices, so use capacity at arbitrary targets.
    let M := fun j i => decide (C.a i%87372=C.a (if j=0 then a else b)%87372)
    obtain ⟨i,hi,q⟩ := Proj.outside (M:=M) (by decide : 2*3<18)
      (fun j _ => C.cap3 C.unP (by decide) _)
    have h₀ := q 0 (by decide)
    have h₁ := q 1 (by decide)
    simp [M] at h₀ h₁
    exact (h i hi (fun v => miss ⟨i,hi,v⟩)).elim h₀ h₁
  obtain ⟨k,hk,mk⟩ := paired
  obtain ⟨l,hl,eq⟩ := mk
  have thin := C.slim hk hl eq
  have single : ∃ i, i<18 ∧ C.Single i := by
    apply Classical.byContradiction
    intro z
    exact C.half fun i hi => Classical.byContradiction fun n => z ⟨i,hi,n⟩
  obtain ⟨i,hi,si⟩ := single
  obtain ⟨v,_,hv,_⟩ := C.til 0
  let t := C.a v+(262116-C.a i)
  have lt := C.lt i hi
  have x : C.b (t+C.a i)=true := by
    rw [show t+C.a i=0+C.a v+262116 by unfold t; omega,C.bp]
    exact hv
  obtain ⟨j,hj,y,_⟩ := C.til (t+131058)
  have sj := (C.link hi hj x y).2.mp si
  have diff := C.distinctZ two thin hi hj si x y
  let c := fun a => if C.Single a then C.a a%809+1 else 0
  have ns : ¬ C.Single k := fun z => z ⟨l,hl,eq⟩
  apply C.color (k:=3) (s:=324) c (by decide)
  · intro u a b ha hb p q
    obtain ⟨s,r⟩ := C.dual two thin ha hb p q
    simp only [c,s,r]
  let v' := fun a : Nat => if a=0 then i else if a=1 then j else k
  apply Proj.many_of_pivots (v:=v') (by decide)
  · intro a _
    unfold v'
    split <;> first | assumption | split <;> assumption
  intro a b ha hb
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;>
    simp [v',c,si,sj,ns,diff,Ne.symm diff]
end Ex.Code
#print axioms Ex.Code.caseP

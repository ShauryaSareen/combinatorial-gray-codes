import Lift
import Room
import Partition
import Anti

namespace Ex.Code
open Multiplier Mixed
variable (C : Code)

theorem totalStep (e : C.Eqn 131058 65529)
    (u : ∀ x, H 65529 C.a x = H 65529 C.a (x+87372)) :
    ∀ x, H 131058 C.a x = H 131058 C.a (x+87372) := by
  intro x
  have h := u x
  rw [← Mixed.lower C.a x (.inl rfl), ← Mixed.lower C.a (x+87372) (.inl rfl)] at h
  simp only [Mixed.D,Int.one_mul,show 2*65529=131058 by rfl] at h
  have := e x
  omega

theorem symS (un : C.Unique 131058)
    (lift : Per C.b 131058 ∨ ∀ i, i<18 → ∀ d, d=87372 ∨ d=174744 →
      C.mate 131058 d i → C.mate 262116 d i)
    (u : ∀ x, H 131058 C.a x = H 131058 C.a (x+87372)) : False := by
  apply C.color (k:=5) (s:=87372) (fun i => C.a i%43686) (by decide)
  · intro t i j hi hj x y
    have q : C.mate 131058 87372 j := by
      have h := C.h1 (x:=C.a j) un hj rfl
      rw [u] at h
      rcases C.ht (x:=C.a j+87372) un with z|z
      · omega
      exact z.2
    have z : ∃ k, k<18 ∧ C.a k%43686=C.a j%43686 ∧ C.b (t+C.a k)=true := by
      rcases lift with p|p
      · obtain ⟨k,hk,e⟩ := q
        exact ⟨k,hk,by omega,(atMod p (y:=t+87372+C.a j) (by omega)).trans y⟩
      obtain ⟨k,hk,e⟩ := p j hj 87372 (.inl rfl) q
      exact ⟨k,hk,by omega,(atMod C.bp (y:=t+87372+C.a j) (by omega)).trans y⟩
    obtain ⟨k,hk,f,g⟩ := z
    obtain ⟨_,_,_,r⟩ := C.til t
    rw [(r i hi x).symm.trans (r k hk g),f]
  · exact Proj.many_of_capacity (d:=3) (by decide)
      (fun i _ => C.cap3 un (by decide) (C.a i))

theorem caseH (e : C.Eqn 131058 65529) (hh : ∀ t, C.D t=C.D (t+131058))
    (alt : (∀ t, C.D t= -C.D (t+65529)) ∨ (∀ x, H 65529 C.a x=H 65529 C.a (x+87372))) :
    False := by
  classical
  have np := C.notOpp hh
  have un := C.uniqH np
  have lift := C.lifts np C.raw
  rcases alt with neg|tot
  · have tr := C.headTri un e
    obtain ⟨a,b,h⟩ := C.partition (.inr rfl) rfl un tr (C.stable (.inr rfl) un e)
      (.inr (lift.imp_right (fun f i hi z =>
        ⟨f i hi _ (.inl rfl) (tr i hi z).1,f i hi _ (.inr rfl) (tr i hi z).2⟩)))
    let c := fun i => if C.mate 131058 65529 i then C.a i%65529+1 else 0
    apply C.color (k:=3) (s:=324) c (by decide)
    · intro t i j hi hj x y
      obtain ⟨p,q⟩ := C.anti un hh neg hi hj x y
      by_cases l : C.mate 131058 65529 i
      · simp [c,l,p.mp l,q l]
      simp [c,l,mt p.mpr l]
    intro v _
    obtain ⟨i,hi,ha,hb,hc,hd⟩ := C.room un a b (v 0) (v 1)
    have m : C.mate 131058 65529 i := by
      apply Classical.byContradiction
      exact fun n => (h i hi n).elim ha hb
    refine ⟨i,hi,fun j hj => ?_⟩
    have z : C.a i%65529≠C.a (v j)%65529 := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact hc
      exact hd
    by_cases l : C.mate 131058 65529 (v j) <;> simp [c,m,l,z]
  exact C.symS un lift (C.totalStep e tot)
end Ex.Code
#print axioms Ex.Code.caseH

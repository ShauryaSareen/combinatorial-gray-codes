import Active
import ProjExtra
import Uniform

namespace Ex
open Multiplier
structure Code where
  a : Nat → Nat
  f : Nat → Bool
  lt : ∀ i, i<18 → a i<262116
  sep : ∀ t u, t<262116 → u<262116 →
    (∀ i, i<18 → f ((t+a i)%262116)=f ((u+a i)%262116)) → t=u
  dil : ∀ q, Nat.Coprime q 18 → 0<q → ∀ t,
    Net.sum (fun i => (Multiplier.changes 262116 f (t+q*a i)).toNat) 18 = 1

theorem reduce18 (h : Net.Attains 18 262116) : Nonempty Code := by
  obtain ⟨f,a,hp,lt,s,u⟩ := h
  exact ⟨⟨a,f,lt,s,of_flip hp u⟩⟩

namespace Code
variable (C : Code)
def w (t i : Nat) := C.f ((t+C.a i)%262116)
def b := Multiplier.changes 262116 C.f
theorem bp : Per C.b 262116 := by
  intro t
  simp [b,Multiplier.changes,show t+262116+1=t+1+262116 by omega]
theorem per (t i : Nat) (_ : i<18) : C.w (t+262116) i=C.w t i := by
  simp [w, show t+262116+C.a i=t+C.a i+262116 by omega]
theorem flip (t i : Nat) (_ : i<18) : (C.w t i != C.w (t+1) i)=C.b (t+C.a i) := by
  simp [b,w,Multiplier.changes,show t+1+C.a i=t+C.a i+1 by omega]
theorem one (t : Nat) : Net.sum (fun i => (C.b (t+C.a i)).toNat) 18 = 1 := by
  simpa only [Nat.one_mul] using C.dil 1 (by decide) (by decide) t
theorem til : Tiles 18 C.a C.b := tile_eq.mpr C.one
theorem pr (t : Nat) : Net.sum (fun i => (C.b (t+809*C.a i)).toNat) 18 = 1 :=
  C.dil 809 (by decide) (by decide) t
theorem inj {i j : Nat} (hi : i<18) (hj : j<18) (h : C.a i%324=C.a j%324) : i=j :=
  inject324 C.bp C.one hi hj h
theorem color {k s : Nat} (c : Nat → Nat)
    (cases18 : (k=3 ∧ s=324) ∨ (k=3 ∧ s=29124) ∨ (k=5 ∧ s=87372))
    (same : ∀ t i j, i<18 → j<18 → C.b (t+C.a i)=true →
       C.b (t+s+C.a j)=true → c i=c j) : ¬ Proj.Many 18 k c :=
  Proj.color18 (w:=C.w) c cases18 C.sep C.per C.flip C.til same
theorem cover {k : Nat} {c : Nat → Nat} (h : ¬ Proj.Many 18 k c) :
    ∃ u : Nat → Nat, (∀ j, j<k-1 → u j<18) ∧ ∀ i, i<18 → ∃ j, j<k-1 ∧ c i=c (u j) := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro u hu
  apply Classical.byContradiction
  intro bad'
  apply bad
  refine ⟨u,hu,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro bad''
  exact bad' ⟨i,hi,fun j hj eq => bad'' ⟨j,hj,eq⟩⟩
theorem cover9 : ∃ c d, ∀ i, i<18 → C.a i%9=c ∨ C.a i%9=d := by
  obtain ⟨u,_,h⟩ := cover (C.color (k:=3) (s:=29124) (fun i => C.a i%9)
    (by decide) (fun _ _ _ hi hj x y => active9 C.bp C.one hi hj x y (by omega)))
  refine ⟨C.a (u 0)%9,C.a (u 1)%9,fun i hi => ?_⟩
  obtain ⟨j,hj,e⟩ := h i hi
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact .inl e
  · exact .inr e
theorem cover27 : ∃ u : Nat → Nat, (∀ j, j<4 → u j<18) ∧
    ∀ i, i<18 → ∃ j, j<4 ∧ C.a i%27=C.a (u j)%27 :=
  cover (C.color (k:=5) (s:=87372) (fun i => C.a i%27)
    (by decide) (fun _ _ _ hi hj x y => active3 C.bp C.one hi hj x y (by omega)))
theorem cnt (t : Nat) : Net.sum (fun k => (C.b (t+7281*k)).toNat) 36 = 2 := by
  obtain ⟨_,_,h⟩ := C.cover9
  exact Uniform.count C.bp C.pr h t

theorem half (h : ∀ i, i<18 → ∃ j, j<18 ∧ (C.a i+131058)%262116=C.a j%262116) : False := by
  apply Proj.half18 (w:=C.w) C.sep C.per
  intro i hi
  obtain ⟨j,hj,e⟩ := h i hi
  refine ⟨j,hj,fun t => ?_⟩
  unfold w
  rw [show t+131058+C.a i=t+(C.a i+131058) by omega, Nat.add_mod t, e, ← Nat.add_mod]

theorem nz (h : Per C.b 324) : False := by
  apply C.color (k:=3) (s:=324) id (by decide)
  · intro t i j hi hj x y
    rw [show t+324+C.a j=t+C.a j+324 by omega, h] at y
    obtain ⟨l,_,_,u⟩ := C.til t
    exact (u i hi x).symm.trans (u j hj y)
  · intro u _
    simp only [id_eq]
    by_cases h0 : 0=u 0 ∨ 0=u 1
    · by_cases h1 : 1=u 0 ∨ 1=u 1
      · refine ⟨2,by decide,fun j hj => ?_⟩
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega
      · refine ⟨1,by decide,fun j hj => ?_⟩
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega
    · refine ⟨0,by decide,fun j hj => ?_⟩
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega
end Code
end Ex
#print axioms Ex.Code.cnt

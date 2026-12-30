import Ternary
namespace Ternary
open Multiplier Net
set_option maxHeartbeats 1800000
variable {F x : Nat → Nat} {a k v C R n : Nat}

theorem lessCnt (n : Nat) (x : Nat → Nat) (m : Nat) : cnt n x (m*3) ≤ cnt n x m := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    apply Nat.add_le_add ih
    by_cases h : x n%(m*3)=0
    · have u := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right m 3) (Nat.dvd_of_mod_eq_zero h))
      simp [hit,h,u]
    · simp [hit,h]

theorem collapse (p : Per F (3^k*3)) (h : Balance n x F R) :
    ∃ G, Per G (3^k) ∧ Balance n x G (R*3) := by
  let D := 3^k
  refine ⟨fun t => F t+F (t+D)+F (t+D+D),?_,?_⟩
  · intro t
    change F (t+D)+F (t+D+D)+F (t+D+D+D) = _
    rw [show t+D+D+D=t+3^k*3 by unfold D;omega,p]
    dsimp only;omega
  · intro c s t hc
    have aux (u : Nat) : sum (fun i => F (t+(c+6*s)*x i+u)) n = R := by
      simp only [Nat.add_right_comm t _ u]; exact h c s _ hc
    simp only [Nat.add_assoc (t+_) D D,cntAdd,h c s t hc,aux];omega

theorem tree (nc : ¬3 ∣ C) (p : Per F (3^k))
    (h : Balance (2*3^a) x F (C*3^v)) : cnt (2*3^a) x (3^k) ≤ 2*3^v := by
  induction k generalizing v F with
  | zero =>
    have z (t) : F t = F 0 := by simpa [Nat.mod_one] using (modPer p t).symm
    have r := h 1 0 0 (.inl rfl)
    simp only [z,cntConst] at r
    have dv : 3^a ∣ C*3^v := by rw [← r];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
    have e := ((prime_cop prime3 nc).pow_left a).dvd_of_dvd_mul_left dv
    exact Nat.le_trans (sumle (by intro i _;unfold hit;cases decide (x i%3^0=0) <;> decide))
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pow_pos (by decide : 0<3)) e))
  | succ k ih =>
    rw [Nat.pow_succ] at p ⊢
    rcases splitLevel p h with per|size
    · exact Nat.le_trans (lessCnt _ _ _) (ih per h)
    obtain ⟨G,gp,gh⟩ := collapse p h
    rw [Nat.mul_assoc,←Nat.pow_succ] at gh
    have z := ih gp gh
    rw [size,Nat.pow_succ] at z
    omega


theorem sliceBalance {b : Nat → Bool} {u : Nat → Nat} {P m r : Nat}
    (pm : 0<m) (pr : 0<r) (size : P=m*r)
    (per : Per b P) (tile : Tiles (2*3^a) u b) (e : Nat) :
    ∃ F, Per F m ∧ Balance (2*3^a) (fun i => u i+e) F r := by
  let F := fun t => sum (fun j => (b (t+m*j)).toNat) r
  refine ⟨F,?_,?_⟩
  · intro t
    have p : Per (fun j => (b (t+m*j)).toNat) r := by
      intro j
      dsimp only
      rw [Nat.mul_add,←Nat.add_assoc,←size,per]
    have z := slide (fun j => (b (t+m*j)).toNat) r p 1
    simp only [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.add_right_comm t (m*_) m] at z
    exact z
  · intro c s t hc
    have cop : (c+6*s).Coprime (2*3^a) := by
      rw [Nat.coprime_mul_iff_right]
      constructor
      · rw [show 6*s=2*(3*s) by omega,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_left]
        rcases hc with rfl|rfl <;> decide
      apply Nat.Coprime.pow_right
      rw [show 6*s=3*(2*s) by omega,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_left]
      rcases hc with rfl|rfl <;> decide
    have y := tile_eq.mp (dilate (size.symm ▸ Nat.mul_pos pm pr : 0<P) cop (by omega) per tile)
    unfold F
    rw [exchange];apply Eq.trans _ (Nat.mul_one r)
    apply total
    intro j _
    refine Eq.trans ?_ (y (t+(c+6*s)*e+m*j))
    apply cntEq;intro i _
    dsimp only;rw [Nat.mul_add (c+6*s)]
    congr 2 <;> omega


theorem factor (s : Nat) (hs : 0<s) : ∃ k C, 0<C ∧ ¬3∣C ∧ s=3^k*C := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : 3∣s
    · obtain ⟨d,rfl⟩ := h
      obtain ⟨k,C,hc,nd,e⟩ := ih d (by omega) (by omega)
      exact ⟨k+1,C,hc,nd,by rw [e,Nat.pow_succ];ac_rfl⟩
    exact ⟨0,s,hs,h,by simp⟩

theorem translateHit (m x y : Nat) (pos : 0<m) :
    (decide (x%m=y%m)).toNat = hit m (x+(m-1)*y) := by
  have eq : x%m=y%m ↔ (x+(m-1)*y)%m=0 := by
    have r : y+(m-1)*y=m*y := by rw [Nat.add_comm,←Nat.succ_mul,show (m-1).succ=m by omega]
    constructor
    · intro h
      rw [Nat.add_mod,h,←Nat.add_mod,r,Nat.mul_mod_right]
    intro h
    have q := congrArg (fun z => (z+y)%m) h
    dsimp only at q
    rw [Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm ((m-1)*y),r,Nat.add_mul_mod_self_left,Nat.zero_add] at q
    exact q
  simp only [hit,eq]

theorem deficit {P K : Nat} (h : Attains (2*3^a) P) (dv : 3∣P)
    (hk : K ≤ 2*3^a) (many : (K-1)*6 < 2*3^a) :
    STGC.F (2*3^a) K 3 ≤ 2^(2*3^a)-P := by
  have hp : 0<P := by obtain ⟨_,_,g,_⟩ := h; exact g
  obtain ⟨s,hs⟩ := dv
  rw [Nat.mul_comm] at hs
  obtain ⟨k,C,cp,nd,sc⟩ := factor s (by omega)
  obtain ⟨w,u,b,sep,per,flip,bp,tile⟩ := Dense.bridge h
  have pm := Nat.pow_pos (n:=k) (by decide : 0<3)
  apply STGC.deficit hk
  apply Proj.colorBound (fun i => u i%(3^k)) hs (by decide) sep per flip tile
  · intro t i l hi hl q r
    apply activePrimePower prime3 (show 3^k ∣ s from ⟨C,sc⟩) (by omega) (by decide : Nat.Coprime 3 2)
      (j:=1) _ tile hi hl q r
    · exact (Nat.add_mod_right _ _).symm
    · rw [Nat.pow_one,←hs];exact bp
  apply Proj.many_of_capacity many
  intro i _
  have size : P=3^k*(C*3^1) := by rw [hs,sc,Nat.pow_one,Nat.mul_assoc]
  obtain ⟨F,p,g⟩ := sliceBalance pm (Nat.mul_pos cp (by decide : 0<3^1)) size bp tile ((3^k-1)*u i)
  exact Nat.le_trans (Nat.le_of_eq (cntEq fun j _ => translateHit _ (u j) (u i) pm)) (tree nd p g)

theorem full162 {P} (h : Attains 162 P) : P ≤ 2^162 - 268435540 := by
  have d := divides h
  have v := deficit (a:=4) (K:=27) h (Nat.dvd_trans (by decide : 3∣2*162) d) (by decide) (by decide)
  have e : STGC.F (2*3^4) 27 3 = 268435456 := by decide +kernel
  rw [e] at v
  omega

theorem preliminary54 {P} (h : Attains 54 P) : P ≤ 2^54 - 1108 := by
  have d := divides h
  have v := deficit (a:=3) (K:=9) h (Nat.dvd_trans (by decide : 3∣2*54) d) (by decide) (by decide)
  have e : STGC.F (2*3^3) 9 3 = 1024 := by decide +kernel
  rw [e] at v
  omega

end Ternary
#print axioms Ternary.full162
#print axioms Ternary.preliminary54

namespace Circular
theorem upperBounds :
    (∀ P, Feasible 54 P → P ≤ 2^54-1108) ∧
    (∀ P, Feasible 162 P → P ≤ 2^162-268435540) :=
  ⟨fun P h => Ternary.preliminary54 ((equivalent _ P).mp h),
   fun P h => Ternary.full162 ((equivalent _ P).mp h)⟩

theorem lastCase :
    (∀ P, Feasible 54 P → P ≤ 2^54-1216) ↔
     ¬ Feasible 54 (108*166799986198897) := by
  constructor
  · intro h y
    have z := h _ y
    omega
  intro h P x
  have a := upperBounds.1 P x
  have d := Net.divides ((equivalent _ P).mp x)
  by_cases e : P = 108*166799986198897
  · exact False.elim (h (e ▸ x))
  omega
end Circular
#print axioms Circular.upperBounds
#print axioms Circular.lastCase

import Uniform
import Active

/-!
A pair of changes modulo 7281 must separate modulo 4.
We first prove that two changes exhaust the 36-point fibre.
Then a single mod-4 class would make a 9-point tiling count even.
-/
namespace Pair
open Net
open Multiplier
set_option maxHeartbeats 350000

variable {a : Nat → Nat} {b : Nat → Bool}

theorem two {f : Nat → Nat} {n i j : Nat} (hi : i<n) (hj : j<n)
    (ij : i≠j) (u : f i=1) (v : f j=1) : 2≤sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases e : i=n
    · have := positive (n:=n) (by omega) v
      subst i
      omega
    by_cases e' : j=n
    · have := positive (n:=n) (by omega) u
      subst j
      omega
    have := ih (by omega) (by omega)
    omega

theorem three {f : Nat → Nat} {n i j k : Nat} (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (u : f i=1) (v : f j=1) (w : f k=1) :
    3≤sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases e : i=n
    · have := two (n:=n) (by omega) (by omega) jk v w
      subst i
      omega
    by_cases e' : j=n
    · have := two (n:=n) (by omega) (by omega) ik u w
      subst j
      omega
    by_cases e'' : k=n
    · have := two (n:=n) (by omega) (by omega) ij u v
      subst k
      omega
    have := ih (by omega) (by omega) (by omega)
    omega

theorem close (per : ∀ t, b (t+262116)=b t)
    (cnt : ∀ t, sum (fun k => (b (t+7281*k)).toNat) 36 = 2)
    {t u : Nat} (ht : b t=true) (hu : b u=true) (hu' : u%7281=t%7281) (ne : u%4≠t%4)
    (v : Nat) (hv : b v=true) (hv' : v%7281=t%7281) :
    v%262116=t%262116 ∨ v%262116=u%262116 := by
  let f := fun k => (b (t%7281+7281*k)).toNat
  have hit (w : Nat) (hw : b w=true) (e : w%7281=t%7281) :
      ∃ k, k<36 ∧ f k=1 ∧ t%7281+7281*k=w%262116 := by
    let k := (w%262116)/7281
    have z : t%7281+7281*k=w%262116 := by unfold k; omega
    refine ⟨k,by omega,?_,z⟩
    unfold f
    rw [z,modPer per,hw]
    rfl
  obtain ⟨i,hi,x,hx⟩ := hit t ht rfl
  obtain ⟨j,hj,y,hy⟩ := hit u hu hu'
  obtain ⟨k,hk,z,hz⟩ := hit v hv hv'
  by_cases e : i=k
  · left; omega
  by_cases d : j=k
  · right; omega
  have h := three hi hj hk (by omega) e d x y z
  have g : sum f 36=2 := cnt _
  omega

theorem split4 (f : Nat → Nat) (n : Nat)
    (h : ∀ k, f (4*k+1)=0 ∧ f (4*k+2)=0 ∧ f (4*k+3)=0) :
    sum f (4*n)=sum (fun k => f (4*k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [sum,h n, Nat.add_zero,ih]

theorem nine (cnt : ∀ t, sum (fun k => (b (t+7281*k)).toNat) 36 = 2)
    (t : Nat) (mono : ∀ v, b v=true → v%7281=t%7281 → v%4=t%4) :
    sum (fun k => (b (t+29124*k)).toNat) 9=2 := by
  let f := fun k => (b (t+7281*k)).toNat
  have z (k : Nat) (j : Nat) (h : 1≤j) (h' : j≤3) : f (4*k+j)=0 := by
    unfold f
    cases e : b (t+7281*(4*k+j)) with
    | true => have := mono _ e (by omega); omega
    | false => rfl
  have w := split4 f 9 (fun k => ⟨z k 1 (by decide) (by decide),
      z k 2 (by decide) (by decide),z k 3 (by decide) (by decide)⟩)
  have c : sum f (4*9) = 2 := cnt t
  rw [w] at c
  simpa only [f,←Nat.mul_assoc] using c

theorem even {f : Nat → Nat} {n : Nat} (h : ∀ i, i<n → f i=0 ∨ f i=2) :
    sum f n%2=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [sum]
    omega


theorem undo809 {x y : Nat} (h : (809*x)%9=(809*y)%9) : x%9=y%9 := by
  have inv (k : Nat) : (8*(809*k))%9=k%9 := by
    rw [show 8*(809*k)=k+9*(719*k) by omega,Nat.add_mul_mod_self_left]
  rw [←inv x, ←inv y, Nat.mul_mod, Nat.mul_mod 8 (809*y), h]

theorem lift809 {x y : Nat} (h : (809*x)%9=(809*y)%9) :
    (809*x)%7281=(809*y)%7281 := by
  rw [show 7281=809*9 by rfl,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,undo809 h]

theorem haveOther (per : ∀ t, b (t+262116)=b t)
    (til809 : ∀ t, sum (fun i => (b (t+809*a i)).toNat) 18 = 1)
    (cnt : ∀ t, sum (fun k => (b (t+7281*k)).toNat) 36 = 2)
    {t : Nat} (ht : b t=true) :
    ∃ u, b u=true ∧ u%7281=t%7281 ∧ u%4≠t%4 := by
  apply Classical.byContradiction
  intro no
  have mono (v : Nat) (hv : b v=true) (e : v%7281=t%7281) : v%4=t%4 :=
    Classical.byContradiction (fun ne => no ⟨v,hv,e,ne⟩)
  let T := t + 262115*(809*a 0)
  have hit : b (T+809*a 0)=true := by
    rw [show T+809*a 0=t+262116*(809*a 0) by unfold T; omega,mulPer per]
    exact ht
  let f := fun j k => (b (T+29124*k+809*a j)).toNat
  have check (j : Nat) (hj : j<18) : sum (f j) 9=0 ∨ sum (f j) 9=2 := by
    by_cases e : ∃ k, b (T+29124*k+809*a j)=true
    · right
      obtain ⟨k,hk⟩ := e
      have eq := active9 (a:=fun i => 809*a i) (t:=T+29124*k) (u:=T)
          per til809 hj (by decide : 0<18) hk hit (Nat.add_mul_mod_self_left _ _ _)
      have r : (T+809*a j)%7281=t%7281 := by
        have r1 := lift809 eq
        rw [Nat.add_mod, r1, ←Nat.add_mod,
            show T+809*a 0=t+7281*(36*(809*a 0)) by unfold T; omega,
            Nat.add_mul_mod_self_left]
      have s := mono _ hk (by
        rw [Nat.add_right_comm,show 29124*k=7281*(4*k) by omega,Nat.add_mul_mod_self_left]
        exact r)
      rw [Nat.add_right_comm T,show 29124*k=4*(7281*k) by omega,Nat.add_mul_mod_self_left] at s
      have c := nine cnt (T+809*a j) (fun v hv e => (mono v hv (e.trans r)).trans s.symm)
      rw [←c]
      apply Uniform.congr_sum
      intro l _
      unfold f
      rw [Nat.add_right_comm]
    · left
      have zero : sum (f j) 9=9*0 := by
        apply total
        intro k _
        unfold f
        cases hk : b (T+29124*k+809*a j) with
        | true => exact (e ⟨k,hk⟩).elim
        | false => rfl
      exact zero
  have ev := even (f:=fun j => sum (f j) 9) check
  rw [swap f 18 9] at ev
  have zz : sum (fun k => sum (fun j => f j k) 18) 9=9*1 :=
    total (fun k _ => til809 (T+29124*k))
  rw [zz] at ev
  exact (by decide : ¬(9*1)%2=0) ev

theorem other (per : ∀ t, b (t+262116)=b t)
    (til809 : ∀ t, sum (fun i => (b (t+809*a i)).toNat) 18 = 1)
    (cnt : ∀ t, sum (fun k => (b (t+7281*k)).toNat) 36 = 2)
    {t : Nat} (ht : b t=true) :
    ∃ u, u<262116 ∧ b u=true ∧ u%7281=t%7281 ∧ u%4≠t%4 ∧
      ∀ v, b v=true → v%7281=t%7281 → v%262116=t%262116 ∨ v%262116=u := by
  obtain ⟨u,h,e,n⟩ := haveOther per til809 cnt ht
  exact ⟨u%262116,by omega,(modPer per u).trans h,by omega,by omega,close per cnt ht h e n⟩

end Pair
#check @Pair.other
#print axioms Pair.other

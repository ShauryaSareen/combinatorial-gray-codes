import Cover
open DD Flux
namespace BandFlow
variable {n r : Nat} {hn : 0<n} {x : Word n}

theorem finValues (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map]
    have t : (List.range (n+1))=0::(List.range n).map (fun i => 1+i) := by
      rw [Nat.add_comm n 1,List.range_add];rfl
    rw [t,←ih,List.map_map]
    simp [Function.comp_def,Nat.add_comm]

def ones (v : DD.W) (k : Nat) := ((List.range k).filter v).length

theorem ones_weight (hn : 0<n) (x : Word n) :
    ones (stream hn x) n=weight x := by
  rw [ones,←finValues,List.filter_map,List.length_map]
  have h : (stream hn x ∘ Fin.val)=x := by
    funext i;simp [stream,Nat.mod_eq_of_lt i.isLt]
  rw [h]; rfl

theorem repeated {v : W} {k : Nat} (per : Per v k) (t : Nat) :
    ones v (k*t)=ones v k*t := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    have eq : (v ∘ (fun j => k+j)) = v := by funext j;exact per.atAdd j
    rw [Nat.mul_succ,Nat.add_comm,ones,List.range_add,List.filter_append,List.length_append,
      List.filter_map,List.length_map,eq]
    change ones v k+ones v (k*t)=_
    rw [ih,Nat.mul_succ,Nat.add_comm]

theorem repeats (bad : ¬Free hn x) :
    ∃ t : Nat, 1<t ∧ t ∣ n ∧ t ∣ weight x := by
  obtain ⟨k,g⟩ := Per.root (periodic hn x) hn
  obtain ⟨t,q⟩ := g.dvd (periodic hn x)
  have small : k<n := by
    apply Nat.lt_of_not_ge;intro h
    apply bad
    intro d l e
    by_cases z : d=0
    · exact z
    have := g.2.2 d (by omega) ((fixed_iff d).mp e)
    omega
  have u : 1<t := by
    by_cases z : t=0
    · rw [z,Nat.mul_zero] at q;omega
    by_cases v : t=1
    · rw [v,Nat.mul_one] at q;omega
    omega
  refine ⟨t,u,⟨k,q.trans (Nat.mul_comm _ _)⟩,?_⟩
  have e := repeated g.2.1 t
  rw [←q,ones_weight] at e
  exact ⟨_,e.trans (Nat.mul_comm _ _)⟩

theorem coprimeCovered (lo : 7≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (clean : ∀ k, r≤k → k≤n-r → ∀ t, t ∣ n → t ∣ k → t≤1) :
    Covered (n:=n) (by omega) r := by
  apply freeCovered lo odd lr hr
  intro a b
  apply Classical.byContradiction;intro bad
  obtain ⟨t,u,l,k⟩ := repeats bad
  exact Nat.not_le_of_lt u (clean _ b.1 b.2 t l k)

theorem narrowCovered (lo : 7≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (width : ∀ t, t ∣ n → 1<t → n-2*r < t) :
    Covered (n:=n) (by omega) r := by
  apply coprimeCovered lo odd lr hr
  intro k l h t d e
  by_cases z : t≤1
  · exact z
  have w := width t d (by omega)
  have g : t∣2*k := Nat.dvd_mul_left_of_dvd e _
  by_cases u : 2*k<n
  · have := Nat.le_of_dvd (show 0<n-2*k by omega) (Nat.dvd_sub d g);omega
  have := Nat.le_of_dvd (show 0<2*k-n by omega) (Nat.dvd_sub g d);omega

theorem middleCovered {m : Nat} (lo : 3≤m) :
    Covered (n:=2*m+1) (by omega) m := by
  apply narrowCovered (by omega) (by omega) (by omega) (by omega)
  intro t _ u;omega
end BandFlow

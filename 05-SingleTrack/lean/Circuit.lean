import Equality

/-! The root circuit uses one active-label contact for each singleton that
    wraps through a row. A mark is the position of the weight-one endpoint
    in its active row. Non-active rows are zero. -/
namespace PrimeTracks
open Gray06D Gray06E
variable {m n d z h j x : Nat}

def Mark (m d h x : Nat) : Prop := h<x ∧ x≤m+h ∧ ¬ d ∣ x

theorem mark_small (dm : d ∣ m) (xd : 0<x) (xl : x<d) (hl : h<d) (dl : d≤m) :
    ∃ y, Mark m d h y ∧ y%d=x := by
  have nd : ¬ d ∣ x := fun v => Nat.not_le.mpr xl (Nat.le_of_dvd xd v)
  by_cases e : h<x
  · exact ⟨x,⟨e,by omega,nd⟩,Nat.mod_eq_of_lt xl⟩
  refine ⟨m+x,⟨by omega,by omega,fun h => nd ((Nat.dvd_add_iff_right dm).mpr h)⟩,?_⟩
  rw [←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd dm,Nat.zero_add,Nat.mod_eq_of_lt xl]

theorem mark_direction (dn : d ∣ n) (dm : d ∣ m) (dl : d≤m) (hl : h<d)
    (move : ∀ x, Mark m d h x → Mark m d j ((x+z)%n)) : d ∣ z := by
  have dp : 0<d := by omega
  have lt := Nat.mod_lt z dp
  by_cases e : z%d=0
  · exact Nat.dvd_of_mod_eq_zero e
  obtain ⟨x,hx,eq⟩ := mark_small dm (x:=d-z%d) (by omega) (by omega) hl dl
  apply False.elim
  apply (move x hx).2.2
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mod_mod_of_dvd _ dn,Nat.add_mod,eq,Nat.sub_add_cancel (by omega),Nat.mod_self]

theorem mark_separate (dn : d ∣ n) (dm : d ∣ m) (dl : d≤m) (wide : 3*m≤n)
    (hl : h+1<d) (jl : j+1<d) (zl : z<n)
    (move : ∀ x, Mark m d h x → Mark m d j ((x+z)%n)) : z=0 ∧ h=j := by
  have dz := mark_direction dn dm dl (by omega : h<d) move
  have i : Mark m d h (d-1) := ⟨by omega,by omega,fun v =>
    Nat.not_le.mpr (show d-1<d by omega) (Nat.le_of_dvd (by omega) v)⟩
  have k : Mark m d h (m-1) := by
    refine ⟨by omega,by omega,?_⟩
    intro dv
    have e : d ∣ 1 := by
      have e := Nat.dvd_sub dm dv
      rwa [show m-(m-1)=1 by omega] at e
    have := Nat.eq_one_of_dvd_one e
    omega
  have a := (move (d-1) i).2.1
  have q : ((d-1+z)%n)%d=d-1 := by
    rw [Nat.mod_mod_of_dvd _ dn,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd dz,Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
  have lower := Nat.mod_le ((d-1+z)%n) d
  rw [q] at lower
  have small : d-1+z<n := by
    by_cases c : d-1+z<n
    · exact c
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at lower
    omega
  rw [Nat.mod_eq_of_lt small] at a
  have b := (move (m-1) k).2.1
  rw [Nat.mod_eq_of_lt (by omega)] at b
  have e := Nat.eq_zero_of_dvd_of_lt dz (by omega)
  subst z
  refine ⟨rfl,?_⟩
  have v := (move (h+1) ⟨by omega,by omega,fun u =>
    Nat.not_le.mpr hl (Nat.le_of_dvd (by omega) u)⟩).1
  rw [Nat.mod_eq_of_lt (by omega)] at v
  by_cases hh : h=0
  · omega
  have w := (move (m+h) ⟨by omega,by omega,fun u =>
    Nat.not_le.mpr (show h<d by omega)
      (Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right dm).mpr u))⟩).2.1
  rw [Nat.mod_eq_of_lt (by omega)] at w
  omega

theorem mark_step (dm : d ∣ m) (dl : d≤m) (hl : h+1<d) :
    Mark m d (h+1) x ↔ (Mark m d h x ∧ x≠h+1) ∨ x=m+(h+1) := by
  have nd : ¬ d ∣ m+(h+1) := fun v => Nat.not_le.mpr hl
    (Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right dm).mpr v))
  unfold Mark
  constructor
  · rintro ⟨a,b,c⟩
    by_cases e : x=m+(h+1)
    · exact .inr e
    exact .inl ⟨⟨by omega,by omega,c⟩,by omega⟩
  rintro (⟨⟨a,b,c⟩,e⟩|rfl)
  · exact ⟨by omega,by omega,c⟩
  exact ⟨by omega,by omega,nd⟩

theorem mark_end (dm : d ∣ m) (dl : 1<d) :
    Mark m d (d-1) x ↔ ∃ y, Mark m d 0 y ∧ x=y+d := by
  constructor
  · rintro ⟨a,b,c⟩
    have u : d<x := by by_cases e : x=d
                       · subst x;exact False.elim (c (Nat.dvd_refl _))
                       omega
    refine ⟨x-d,⟨by omega,by omega,fun v => c ?_⟩,by omega⟩
    rw [←Nat.sub_add_cancel (Nat.le_of_lt u)]
    exact Nat.dvd_add v (Nat.dvd_refl d)
  rintro ⟨y,⟨a,b,c⟩,rfl⟩
  have z : y≠m := by intro e;rw [e] at c;contradiction
  exact ⟨by omega,by omega,fun u => c ((Nat.dvd_add_iff_left (Nat.dvd_refl d)).mpr u)⟩

def len (d : Nat) := if d=1 then 1 else d-1

def Site (m d h x : Nat) : Prop :=
  if d=1 then h≤x ∧ x<m+h else Mark m d h x

theorem site_step (dm : d ∣ m) (dl : d≤m) (hl : h<len d) :
    ∃ y, y<m ∧ Site m d h y ∧
    (∀ x, Site m d (h+1) x ↔ (Site m d h x ∧ x≠y) ∨ x=m+y) := by
  unfold len at hl
  by_cases e : d=1
  · rw [if_pos e] at hl
    refine ⟨0,by omega,?_,?_⟩ <;> simp only [Site,if_pos e] <;> omega
  rw [if_neg e] at hl
  refine ⟨h+1,by omega,?_,?_⟩
  · rw [Site,if_neg e]
    exact ⟨by omega,by omega,fun u =>
      Nat.not_le.mpr (show h+1<d by omega) (Nat.le_of_dvd (by omega) u)⟩
  intro x
  simp only [Site,if_neg e]
  exact mark_step dm dl (by omega)

theorem site_last (dm : d ∣ m) (dp : 0<d) :
    Site m d (len d) x ↔ ∃ y, Site m d 0 y ∧ x=y+d := by
  by_cases e : d=1
  · subst d
    simp only [Site, len, if_true]
    constructor
    · intro h;exact ⟨x-1,by omega,by omega⟩
    rintro ⟨y,a,b⟩;omega
  simp only [Site,len,if_neg e]
  exact mark_end dm (by omega)

theorem site_bounds (dl : d≤m) (dp : 0<d) (wide : 3*m≤n) (hl : h≤len d)
    (hx : Site m d h x) : x<n := by
  unfold Site at hx
  unfold len at hl
  split at hx <;> split at hl <;> try contradiction
  · omega
  unfold Mark at hx
  omega

theorem site_separate (dn : d ∣ n) (dm : d ∣ m) (dl : d≤m) (wide : 3*m≤n)
    (hl : h<len d) (jl : j<len d) (zl : z<n)
    (move : ∀ x, Site m d h x → Site m d j ((x+z)%n)) : z=0 ∧ h=j := by
  by_cases e : d=1
  · simp only [Site,len,if_pos e] at hl jl move
    have a := (move 0 (by omega)).2
    rw [Nat.zero_add,Nat.mod_eq_of_lt zl] at a
    have b := (move (m-1) (by omega)).2
    rw [Nat.mod_eq_of_lt (by omega)] at b
    omega
  simp only [Site,len,if_neg e] at hl jl move
  exact mark_separate dn dm dl wide (by omega) (by omega) zl move

theorem gcd_parameters {p k a : Nat} (hp : PrimeDiv p) (ap : 0<a) (al : a<p^k*p) :
    ∃ d q, 0<d ∧ d ∣ p^k ∧ q.Coprime (p^k*p) ∧ q*d=a := by
  let d := a.gcd (p^k*p)
  have dd : d ∣ p^k*p := Nat.gcd_dvd_right _ _
  have da : d ∣ a := Nat.gcd_dvd_left _ _
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ ap
  have dm := proper_factor hp (Nat.mul_div_cancel' dd) (Nat.lt_of_le_of_lt (Nat.le_of_dvd ap da) al)
  let q := a/d
  have eq : q*d=a := Nat.div_mul_cancel da
  have cp : q.Coprime ((p^k*p)/d) := Nat.coprime_div_gcd_div_gcd dp
  have pd : p ∣ (p^k*p)/d := by
    obtain ⟨u,e⟩ := dm
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [Nat.mul_div_cancel' dd]
    exact ⟨u,by rw [e,Nat.mul_right_comm]⟩
  have qr := cp.coprime_dvd_right pd
  exact ⟨d,q,dp,dm,(qr.pow_right k).mul_right qr,eq⟩
end PrimeTracks

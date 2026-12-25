import Final
/-! F1-08. Binary single-track Gray codes of length p^(k+1), p an odd prime: a tour for every
    offset, and the maximum period. -/
namespace PrimeTracks
open Gray06E Gray06F

/-- Every offset a < n, for n = p^k*p, k ≥ 1. -/
theorem everyTour {p k a : Nat} (hp : PrimeDiv p) (po : p%2=1) (k1 : 1≤k) (al : a<p^k*p) :
    Tour (p^k*p) a := by
  have hp' : DD.Prime p := hp
  have p1 := hp.1
  have pm : p≤p^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k1
    rw [Nat.pow_add,Nat.pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  by_cases big : 5≤p^k
  · exact Assemble.every_tour hp' po big pm al
  have p3 : p=3 := by omega
  subst p3
  have : k=1 := by
    apply Classical.byContradiction; intro n
    have : 3^2≤3^k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  subst this
  exact nineTours al

theorem optimum {p k : Nat} (hp : PrimeDiv p) (po : p%2=1) (k1 : 1≤k) :
    Optimum (p^k*p) (2^(p^k*p)-2^(p^k)) := by
  apply optimum_of_one hp po
  apply everyTour hp po k1
  have := hp.1
  have a : 1≤p^k := Nat.pow_pos (by omega)
  have := Nat.mul_le_mul a this
  omega
end PrimeTracks
#check @PrimeTracks.everyTour
#check @PrimeTracks.optimum
#print Gray06E.PrimeDiv
#print Gray06F.Optimum
#print axioms PrimeTracks.everyTour
#print axioms PrimeTracks.optimum

import Circuit
namespace PrimeTracks
open Gray06D Gray06E
variable {n p k m q d a : Nat}

/-- Support in the physical order when position j in the working order
    stands for physical bit q*j mod n. -/
def Support (n m d q h x : Nat) := ∃ y, Site m d h y ∧ (q*y)%n=x

/-- Marks encode the singleton endpoints. A step replaces one mark by
    the next position in its row. In the old cell choose the doubleton
    endpoint on that row. Its deletion of the old mark realizes a crossing. -/
structure RootCircuit (n m a d q : Nat) : Prop where
  lenPos : 0<len d
  disjoint : ∀ i, i<len d → ∀ j, j<len d → ∀ z, z<n →
    (∀ x, Support n m d q i x → Support n m d q j ((x+z)%n)) → z=0 ∧ i=j
  close : ∀ x, Support n m d q (len d) x ↔ ∃ y, Support n m d q 0 y ∧ (y+a)%n=x
  contact : ∀ i, i<len d → ∃ y, y<m ∧ Support n m d q i ((q*y)%n) ∧
    ¬Support n m d q i ((q*(m+y))%n) ∧
    ∀ x, Support n m d q (i+1) x ↔
      (Support n m d q i x ∧ x≠(q*y)%n) ∨ x=(q*(m+y))%n

theorem site_unique {i y : Nat}
    (hy : Site m d i y) : ¬ Site m d i (m+y) := by
  intro h
  by_cases e : d=1
  · simp only [Site,if_pos e] at hy h
    omega
  simp only [Site,if_neg e, Mark] at hy h
  omega

theorem explicit_circuit (dm : d ∣ m) (dp : 0<d) (mn : m ∣ n) (wide : 3*m≤n)
    (mp : 0<m) (cp : q.Coprime n) (eq : q*d=a) : RootCircuit n m a d q := by
  have dl := Nat.le_of_dvd mp dm
  constructor
  · unfold len;split <;> omega
  · intro i il j jl z zl shift
    obtain ⟨u,ul,eu⟩ := mod_mul_surj cp zl
    have f : ∀ x, Site m d i x → Site m d j ((x+u)%n) := by
      intro x hx
      obtain ⟨y,hy,ey⟩ := shift _ ⟨x,hx,rfl⟩
      have v : y=(x+u)%n := by
        apply mod_mul_inj cp (site_bounds dl dp wide (by omega : j≤len d) hy) (Nat.mod_lt _ (by omega))
        rw [ey,←eu,←Nat.add_mod,Nat.mul_mod_mod,Nat.mul_add]
      exact v ▸ hy
    obtain ⟨u0,ij⟩ := site_separate (Nat.dvd_trans dm mn) dm dl wide il jl ul f
    simp only [u0,Nat.mul_zero,Nat.zero_mod] at eu
    exact ⟨eu.symm,ij⟩
  · intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨v,hv,rfl⟩ := (site_last dm dp).mp hy
      exact ⟨_,⟨v,hv,rfl⟩,by rw [Nat.mod_add_mod,Nat.mul_add,eq]⟩
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v+d,(site_last dm dp).mpr ⟨v,hv,rfl⟩,by rw [Nat.mod_add_mod,Nat.mul_add,eq]⟩
  intro i il
  obtain ⟨y,yl,hy,e⟩ := site_step dm dl il
  have bd {x} : Site m d i x → x<n := site_bounds dl dp wide (by omega : i≤len d)
  refine ⟨y,yl,⟨y,hy,rfl⟩,?_,?_⟩
  · rintro ⟨w,hw,ew⟩
    have el := mod_mul_inj cp (bd hw) (show m+y<n by omega) ew
    exact site_unique hy (el ▸ hw)
  intro x
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases (e w).mp hw with ⟨old,ne⟩|rfl
    · exact .inl ⟨⟨w,old,rfl⟩,fun g => ne (mod_mul_inj cp (bd old) (bd hy) g)⟩
    exact .inr rfl
  rintro (⟨⟨w,hw,rfl⟩,ne⟩|rfl)
  · exact ⟨w,(e w).mpr (.inl ⟨hw,fun h => ne (by rw [h])⟩),rfl⟩
  exact ⟨_,(e _).mpr (.inr rfl),rfl⟩

theorem root_for_offset (hp : PrimeDiv p) (po : p%2=1) (ap : 0<a) (al : a<p^k*p) :
    ∃ d q, 0<d ∧ d∣p^k ∧ q.Coprime (p^k*p) ∧ q*d=a ∧
      RootCircuit (p^k*p) (p^k) a d q := by
  obtain ⟨d,q,dp,dm,cp,eq⟩ := gcd_parameters hp ap al
  have p1 := hp.1
  refine ⟨d,q,dp,dm,cp,eq,explicit_circuit dm dp (Nat.dvd_mul_right _ _) ?_
    (Nat.pow_pos (by omega)) cp eq⟩
  rw [Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ (by omega)
end PrimeTracks
#print axioms PrimeTracks.root_for_offset

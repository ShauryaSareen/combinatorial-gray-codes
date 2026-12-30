import Active
/-! General prime-power local restrictions.
For rp^a heads, p prime coprime to r, the active offset mod p^k is
constant along every order p^j orbit of time if p^(k+j) divides the
period. Primes outside the head count give one further power of p.
Neither bounded offsets nor distinct rows are needed.
-/
namespace Multiplier
set_option maxHeartbeats 1200000
variable {p j k M n r N : Nat} {a : Nat → Nat} {b : Nat → Bool}

theorem remove_powers (hp : PrimeDiv p) (hk : p^k∣M) {g : Nat}
    (h : g∣M*p^j) (hl : ¬p^(k+1)∣g) : g∣M := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at h
    have h1 : p^(k+1)∣M*p^j*p := by
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul_right (Nat.dvd_mul_right_of_dvd hk _) _
    have d := descend hp h1 h hl
    rw [Nat.mul_div_cancel _ (Nat.lt_trans (by decide) hp.1)] at d
    exact ih d

theorem active_orbit (hp : PrimeDiv p) (hk : p^k∣M) (hM : 0<M)
    (per : Per b (M*p^j)) (til : Tiles n a b)
    (cop : ∀ x, Nat.Coprime (1+r*x) n)
    {m : Nat} (cancel : ∀ d, p^(k+1)∣r*d → m∣d)
    {t u i l : Nat} (hi : i<n) (hl : l<n)
    (x : b (t+a i)=true) (y : b (u+a l)=true) (h : t%M=u%M) :
    a i%m=a l%m := by
  have pos : 0<M*p^j := Nat.mul_pos hM (Nat.pow_pos (Nat.lt_trans (by decide) hp.1))
  have aux {t u i l : Nat} (hi : i<n) (hl : l<n)
      (x : b (t+a i)=true) (y : b (u+a l)=true) (h : t%M=u%M) (le : a i≤a l) :
      a i%m=a l%m := by
    let d := a l-a i
    have e : a l=a i+d := by unfold d;omega
    by_cases z : m∣d
    · rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd z,Nat.add_zero,Nat.mod_mod]
    have hd := remove_powers hp hk (Nat.gcd_dvd_right (r*d) (M*p^j))
      (fun q => z (cancel d (Nat.dvd_trans q (Nat.gcd_dvd_left _ _))))
    have eq := collision pos per til cop hi hl x y e
      (by rw [←Nat.mod_mod_of_dvd t hd,h,Nat.mod_mod_of_dvd u hd])
    rw [eq]
  rcases Nat.le_total (a i) (a l) with le|le
  · exact aux hi hl x y h le
  exact (aux hl hi y x h.symm le).symm

theorem activePrimePower (hp : PrimeDiv p) (hk : p^k∣M) (hM : 0<M)
    (hr : p.Coprime r) {e : Nat} (per : Per b (M*p^j)) (til : Tiles (r*p^e) a b)
    {t u i l : Nat} (hi : i<r*p^e) (hl : l<r*p^e)
    (x : b (t+a i)=true) (y : b (u+a l)=true) (h : t%M=u%M) :
    a i%(p^k)=a l%(p^k) := by
  refine active_orbit hp hk hM per til (r:=r*p) ?_ ?_ hi hl x y h
  · intro z
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · rw [Nat.mul_assoc, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_left]
      exact Nat.gcd_one_left r
    apply Nat.Coprime.pow_right
    rw [Nat.mul_comm r p,Nat.mul_assoc, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_left]
    exact Nat.gcd_one_left p
  intro d hd
  rw [Nat.mul_assoc] at hd
  have h1 := (hr.pow_left (k+1)).dvd_of_dvd_mul_left hd
  rw [Nat.pow_succ,Nat.mul_comm p d] at h1
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.lt_trans (by decide) hp.1) h1

theorem activeOutside (hp : PrimeDiv p) (hk : p^k∣M) (hM : 0<M)
    (hr : p.Coprime n) (per : Per b (M*p^j)) (til : Tiles n a b)
    {t u i l : Nat} (hi : i<n) (hl : l<n)
    (x : b (t+a i)=true) (y : b (u+a l)=true) (h : t%M=u%M) :
    a i%(p^(k+1))=a l%(p^(k+1)) := by
  refine active_orbit hp hk hM per til (r:=n) ?_ (fun _ => (hr.pow_left (k+1)).dvd_of_dvd_mul_left) hi hl x y h
  intro z
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_left]
  exact Nat.gcd_one_left n
end Multiplier
#check @Multiplier.activePrimePower
#check @Multiplier.activeOutside
#print axioms Multiplier.activePrimePower
#print axioms Multiplier.activeOutside


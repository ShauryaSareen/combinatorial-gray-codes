import Slice
import Partition

/-!
A density obstruction for arbitrary offsets. Partition heads by the
residue modulo p^k. A slice of modulus d*p^(k+j) has at most d*p^j
positions in any such residue. The active head cannot leave its class
in a time step of order p^j, so each occupied class gives one invariant
binary form. This uses neither primality of q nor maximality of k+j.
-/
namespace Dense
open Multiplier
set_option maxHeartbeats 900000

theorem bridge {n P : Nat} (h : Net.Attains n P) :
    ∃ (w : Nat → Nat → Bool) (u : Nat → Nat) (b : Nat → Bool),
      (∀ t v, t<P → v<P → (∀ i, i<n → w t i=w v i) → t=v) ∧
      (∀ t i, i<n → w (t+P) i=w t i) ∧
      (∀ t i, i<n → (w t i != w (t+1) i)=b (t+u i)) ∧
      Per b P ∧ Tiles n u b := by
  obtain ⟨f,u,hP,_,sep,flip⟩ := h
  let w := fun t i => f ((t+u i)%P)
  refine ⟨w,u,changes P f,sep,?_,?_,?_,?_⟩
  · intro t i _
    simp [w,Nat.add_right_comm t P]
  · intro t i _
    simp [w,changes,show t+1+u i=t+u i+1 by omega]
  · intro t
    simp [changes,show t+P+1=t+1+P by omega]
  · apply tile_eq.mpr
    intro t
    simpa only [Nat.one_mul] using of_flip hP flip 1 (by simp) (by decide) t

theorem classCap {n M D L : Nat} {u : Nat → Nat}
    (pos : 0<D) (posM : 0<M) (eq : M=L*D)
    (inj : ∀ i j, i<n → j<n → u i%M=u j%M → i=j) (i : Nat) :
    Net.sum (fun j => (decide (u j%D=u i%D)).toNat) n ≤ L := by
  let l := fun j => u j%M/D
  have lt (j) (_ : j<n) : l j<L := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [←eq]
    exact Nat.mod_lt _ posM
  have dvd : D∣M := eq.symm ▸ Nat.dvd_mul_left D L
  apply Ex.Code.layer_cap l (fun j => u j%D) lt _ i
  intro a b ha hb x y
  exact inj _ _ ha hb (Ex.Code.layer_unique dvd x y)

theorem general {p k a q r d j K : Nat}
    (hp : PrimeDiv p) (odd : p%2=1) (hr : p.Coprime r)
    (hd : 0<d) (hq : 0<q) (cop : q.Coprime (r*p^a))
    (big : (K-1)*(d*p^j)<r*p^a)
    (c : Net.Attains (r*p^a) (d*p^(k+j)*q)) :
    d*p^(k+j)*q ≤ 2^K * (2^(r*p^a)/(2^K*p^j)*p^j) := by
  obtain ⟨w,u,b,sep,per,flip,bp,tile⟩ := bridge c
  have pos : 0<p := Nat.lt_trans (by decide) hp.1
  let M := d*p^(k+j)
  let s := d*p^k*q
  have hM : 0<M := Nat.mul_pos hd (Nat.pow_pos pos)
  have hs : 0<s := Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos pos)) hq
  have dv : p^k∣s := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have eq : d*p^(k+j)*q=s*p^j := by
    unfold s
    rw [Nat.pow_add,←Nat.mul_assoc, Nat.mul_right_comm (d*p^k)]
  have eqM : M=d*p^j*p^k := by
    unfold M
    rw [Nat.pow_add,Nat.mul_comm (p^k),Nat.mul_assoc]
  have inj (i l) (hi : i<r*p^a) (hl : l<r*p^a) (e : u i%M=u l%M) : i=l := by
    apply slice_injective hM hq cop _ tile hi hl e
    rw [Nat.mul_comm]
    exact bp
  have oddj : p^j%2=1 := by rw [Nat.pow_mod,odd,Nat.one_pow]
  apply Proj.colorBound (fun i => u i%(p^k)) eq oddj sep per flip tile
  · intro t i l hi hl x y
    apply activePrimePower hp dv hs hr (j:=j) _ tile hi hl x y
    · exact (Nat.add_mod_right _ _).symm
    · rw [←eq]; exact bp
  · apply Proj.many_of_capacity big
    exact fun i _ => classCap (Nat.pow_pos pos) hM eqM inj i

theorem bound {p k a q : Nat} (hp : PrimeDiv p) (odd : p%2=1) (hq : 0<q)
    (cop : q.Coprime (2*p^a)) (big : 4*(4*p)<2*p^a)
    (c : Net.Attains (2*p^a) (4*p^(k+1)*q)) :
    4*p^(k+1)*q ≤ 2^5 * (2^(2*p^a)/(2^5*p)*p) := by
  have hr : p.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,odd,Nat.gcd_one_left]
  have b := general (K:=5) (j:=1) hp odd hr (by decide) hq cop
    (by simpa only [Nat.pow_one] using big) c
  simpa only [Nat.pow_one] using b

end Dense
#check @Dense.general
#check @Dense.bound
#print axioms Dense.general
#print axioms Dense.bound

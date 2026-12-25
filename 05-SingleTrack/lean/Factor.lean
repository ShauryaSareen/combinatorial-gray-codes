import Dilation
namespace Multiplier
open Tracks Gray06E Gray06F
variable {n N p s k D i j x y z : Nat} {a : Nat → Nat} {b : Nat → Bool}

theorem times (z) (h : x%N=y%N) : (z*x)%N=(z*y)%N := by
  rw [Nat.mul_mod, h, ←Nat.mul_mod]

theorem remove (h : (x+z)%N=(y+z)%N) : x%N=y%N := by
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

theorem reach (hN : 0<N) (h : D.gcd N ∣ s) : ∃ z, (z*D)%N = s%N := by
  let f := fun t => ∃ z, (t+z*D)%N=s%N
  have v : Per f N := by
    intro t
    simp only [f,Nat.add_right_comm t N,Nat.add_mod_right]
  have w : Per f D := by
    intro t
    apply propext
    constructor
    · rintro ⟨z,e⟩
      exact ⟨z+1,by rw [Nat.succ_mul,←e];congr 1;omega⟩
    rintro ⟨z,e⟩
    refine ⟨z+(N-1),?_⟩
    rw [Nat.add_mul,show t+D+(z*D+(N-1)*D)=t+z*D+N*D by
      have u := Nat.succ_mul (N-1) D
      rw [show (N-1).succ=N by omega] at u
      omega,Nat.add_mul_mod_self_left,e]
  obtain ⟨m,hm⟩ := h
  have u := mulPer (gcdPer w v) m 0
  rw [Nat.zero_add,←hm] at u
  have l : f s := ⟨0,by simp⟩
  rw [u] at l
  simpa only [f,Nat.zero_add] using l

def diff (N i j : Nat) := i + (N-j%N)

theorem difference (hN : 0<N) (x y) : (diff N x y + y)%N = x%N := by
  rw [←Nat.add_mod_mod]
  unfold diff
  rw [Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hN)),Nat.add_mod_right]

theorem move (per : Per b N) (h : x%N=y%N) : b x = b y := by
  rw [←modPer per x,h,modPer per y]

theorem collide (hN : 0<N) (per : Per b N) (tile : Tiles n a b)
    (hi : i<n) (hj : j<n) (h : (D+a j)%N=a i%N)
    (hx : b x=true) (hy : b (x+D)=true) : i=j := by
  let t := diff N x (a j)
  have u : b (t+a j)=true := (move per (difference hN x (a j))).trans hx
  have v : b (t+a i)=true := by
    apply Eq.trans _ hy
    apply move per
    rw [←Nat.add_mod_mod,←h,Nat.add_mod_mod,Nat.add_comm D (a j),←Nat.add_assoc]
    exact Nat.add_mod_eq_add_mod_right _ (difference hN x (a j))
  obtain ⟨l,_,_,un⟩ := tile t
  exact (un i hi v).symm.trans (un j hj u)

theorem conflict (hp' : PrimeDiv p) (hN : 0<N) (per : Per b N) (tile : Tiles (p^k*p) a b)
    (hi : i<p^k*p) (hj : j<p^k*p) (ne : i≠j) (h : (D+a j)%N=a i%N)
    (hx : b x=true) (hy : b (x+z*D)=true) : p ∣ z := by
  apply Classical.byContradiction
  intro nd
  have c := (prime_cop hp' nd).symm
  have d := dilate hN ((c.pow_right k).mul_right c)
    (by by_cases e : z=0
        · subst z;exact False.elim (nd (Nat.dvd_zero p))
        omega) per tile
  have e := times z h
  rw [Nat.mul_add] at e
  exact ne (collide hN per d hi hj e hx hy)

theorem witness (hp : PrimeDiv p) (hN : 0<N) (per : Per b N) (tile : Tiles (p^k*p) a b)
    (hi : i<p^k*p) (hj : j<p^k*p) (ne : i≠j) (h : (D+a j)%N=a i%N)
    (ps : p*s=N) (hx : b x=true) (hy : b (x+s+D)=true) :
    ∃ z, (z*D)%N=s%N ∧ p ∣ z+1 := by
  let g := D.gcd N
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_right D N
  obtain ⟨w,hw⟩ := Nat.gcd_dvd_left D N
  change N=g*u at hu
  change D=g*w at hw
  have m : u*D=N*w := by rw [hw,hu,Nat.mul_left_comm,Nat.mul_assoc]
  have l : p ∣ u := conflict hp hN per tile hi hj ne h hx (by rw [m,mulPer per,hx])
  obtain ⟨v,hv⟩ := l
  have gd : g ∣ s := by
    rw [hv, Nat.mul_left_comm,← ps] at hu
    exact ⟨v, Nat.eq_of_mul_eq_mul_left (by have := hp.1;omega : 0<p) hu⟩
  obtain ⟨z,hz⟩ := reach hN gd
  refine ⟨z,hz,conflict hp hN per tile hi hj ne h hx ?_⟩
  apply Eq.trans _ hy
  apply move per
  rw [Nat.succ_mul,←Nat.add_assoc]
  exact Nat.add_mod_eq_add_mod_right _ (by rw [←Nat.add_mod_mod,hz,Nat.add_mod_mod])

theorem cop_of_next (h : p ∣ z+1) : z.Coprime p := by
  let d := z.gcd p
  have k : d ∣ z+1 := Nat.dvd_trans (Nat.gcd_dvd_right z p) h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left z p)).mpr k)

theorem all_equal (hp : PrimeDiv p) (hN : 0<N) (per : Per b N)
    (tile : Tiles (p^k*p) a b) (ps : p*s=N)
    (hi : i<p^k*p) (hj : j<p^k*p) (ne : i≠j)
    (hx : b (x+a j)=true) (hy : b (x+(s+a i))=true) :
    (∀ w, b w=true → b (w+s)≠true) ∧
    ∃ z, (s+z*a j)%N=(z*a i)%N ∧ p ∣ z+1 := by
  let D := diff N (a i) (a j)
  have d : (D+a j)%N=a i%N := difference hN _ _
  obtain ⟨z,hz,hc⟩ := witness hp hN per tile hi hj ne d ps hx (by
    apply Eq.trans _ hy
    apply move per
    rw [show x+a j+s+D=x+s+(D+a j) by omega, ←Nat.add_mod_mod,d,Nat.add_mod_mod,Nat.add_assoc])
  constructor
  · intro w h hw
    have c := conflict hp hN per tile hi hj ne d h (z:=z) (by
      apply Eq.trans _ hw
      apply move per
      rw [←Nat.add_mod_mod,hz,Nat.add_mod_mod])
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right c).mpr hc)
    have := hp.1
    omega
  refine ⟨z,?_,hc⟩
  have t := times z d
  rw [Nat.mul_add,←Nat.mod_add_mod,hz,Nat.mod_add_mod] at t
  exact t

theorem unique_head (hp : PrimeDiv p) (hN : 0<N) (per : Per b N)
    (tile : Tiles (p^k*p) a b) (ps : p*s=N)
    (hi : i<p^k*p) (hj : j<p^k*p) {l} (hl : l<p^k*p)
    (hx : b (x+a j)=true) (hy : b (x+(s+a i))=true)
    (ux : b (y+a l)=true) (uy : b (y+(s+a i))=true) : j=l := by
  by_cases ej : i=j
  · subst j
    by_cases el : i=l
    · exact el
    exact False.elim ((all_equal hp hN per tile ps hi hl el ux uy).1 _ hx (by
      rw [show x+a i+s=x+(s+a i) by omega];exact hy))
  obtain ⟨no,z,hz,cz⟩ := all_equal hp hN per tile ps hi hj ej hx hy
  by_cases el : i=l
  · subst l
    exact False.elim (no _ ux (by rw [show y+a i+s=y+(s+a i) by omega];exact uy))
  obtain ⟨_,u,hu,cu⟩ := all_equal hp hN per tile ps hi hl el ux uy
  have zs (m : Nat) (c : p ∣ m+1) : (m*s+s)%N=0 := by
    rw [←Nat.succ_mul]
    apply Nat.mod_eq_zero_of_dvd
    rw [←ps]
    exact Nat.mul_dvd_mul_right c s
  have zu := remove ((zs u cu).trans (zs z cz).symm)
  have a1 := times u hz
  have a2 := times z hu
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mod_add_mod,zu,Nat.mod_add_mod] at a1
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm z u] at a2
  have eq := a1.trans a2.symm
  rw [Nat.add_comm (z*s),Nat.add_comm (z*s)] at eq
  have cp := (cop_of_next cu).mul_left (cop_of_next cz)
  have pos := hp.1
  have nz : 0<u*z := by
    by_cases e : u*z=0
    · rw [e] at cp
      have := cp.symm.eq_one_of_dvd (Nat.dvd_zero p)
      omega
    omega
  have d := dilate hN ((cp.pow_right k).mul_right cp) nz per tile
  exact collide hN per d hj hl (D:=0) (by rw [Nat.zero_add];exact (remove eq).symm) hx hx

theorem translated (hp : PrimeDiv p) (hN : 0<N) (per : Per b N)
    (tile : Tiles (p^k*p) a b) (ps : p*s=N)
    (hi : i<p^k*p) : ∃ j, j<p^k*p ∧ ∀ t, b (t+(s+a i))=b (t+a j) := by
  obtain ⟨l,_,hl,_⟩ := tile 0
  let x := diff N (0+a l) (s+a i)
  have hx : b (x+(s+a i))=true := (move per (difference hN _ _)).trans hl
  obtain ⟨j,hj,hb,_⟩ := tile x
  refine ⟨j,hj,?_⟩
  let f := fun t => (b t).toNat
  have pr : Per f N := by intro t; simp only [f, per t]
  have le (t) : f (t+(s+a i)) ≤ f (t+a j) := by
    cases e : b (t+(s+a i)) with
    | false => simp [f,e]
    | true =>
      obtain ⟨l,lk,bl,_⟩ := tile t
      have eq := unique_head hp hN per tile ps hi hj lk hb hx bl e
      subst l
      simp [f,e,bl]
  intro t
  have h := cntStrict (f:=fun u => f (u+(s+a i))) (g:=fun u => f (u+a j))
    (fun u _ => le u) ((cntShift pr _).trans (cntShift pr _).symm) _ (Nat.mod_lt t hN)
  have e (v) : f (t%N+v)=f (t+v) := by
    rw [←modPer pr (t%N+v),Nat.mod_add_mod,modPer pr]
  simp only [e] at h
  unfold f at h
  cases w : b (t+(s+a i)) <;> cases z : b (t+a j) <;> simp [w,z] at h ⊢

theorem reducedFactor (hp : PrimeDiv p) (k) : ReducedSands p k := by
  intro P a b hP dp per _ tile i hi
  exact translated hp hP per tile (Nat.mul_div_cancel' dp) hi
end Multiplier
#print axioms Multiplier.reducedFactor

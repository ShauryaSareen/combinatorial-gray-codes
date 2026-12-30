import Active
/-! Integer sums, dilation averages and cancellation on generated subgroups. -/
namespace Mixed
open Multiplier
set_option maxHeartbeats 2200000

def isum (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => isum f n + f n

def H (m : Nat) (a : Nat → Nat) (x : Nat) : Int :=
  Int.ofNat (Net.sum (fun i => if a i%m=x%m then 1 else 0) 18)

theorem ext {f g : Nat → Int} {m : Nat} (h : ∀ i, i<m → f i=g i) :
    isum f m=isum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [isum, isum, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem add (f g : Nat → Int) (m : Nat) :
    isum (fun i => f i + g i) m = isum f m + isum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [isum,isum,isum, ih];omega

theorem sub (f g : Nat → Int) (m : Nat) :
    isum (fun i => f i - g i) m = isum f m - isum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [isum,isum,isum, ih];omega

theorem scale (c : Int) (f : Nat → Int) (m : Nat) :
    isum (fun i => c * f i) m = c * isum f m := by
  induction m with
  | zero => simp [isum]
  | succ m ih => rw [isum,isum, ih,Int.mul_add]

theorem const (c : Int) (m : Nat) : isum (fun _ => c) m = (m : Int)*c := by
  induction m with
  | zero => simp [isum]
  | succ m ih => simp [isum,ih,Int.add_mul]

theorem swap (f : Nat → Nat → Int) (m n : Nat) :
    isum (fun i => isum (f i) n) m = isum (fun j => isum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [isum,const]
  | succ m ih => simp only [isum,ih,add]

theorem shift (f : Nat → Int) (m : Nat) :
    isum (fun i => f (i+1)) m + f 0 = isum f m + f m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [isum,isum];omega

variable {g : Nat → Int} {N m d : Nat}
theorem atMod {α : Type} {f : Nat → α} (p : Per f N) {x y : Nat} (h : x%N=y%N) : f x=f y := by
  rw [←modPer p x,h,modPer p y]

theorem perDvd {α : Type} {f : Nat → α} (p : Per f N) (h : N∣m) : Per f m := by
  obtain ⟨k,rfl⟩ := h
  exact mulPer p k

def avg (g : Nat → Int) (N d t : Nat) := isum (fun i => g (t+d*i)) N

theorem avgPer (p : Per g N) (d : Nat) : Per (avg g N d) (d.gcd N) := by
  apply gcdPer
  · intro t
    have r := shift (fun i => g (t+d*i)) N
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_succ,←Nat.add_assoc,
      Nat.add_right_comm t (d*_),Nat.mul_comm d N,mulPer p d _] at r
    unfold avg;omega
  intro t
  apply ext
  intro i _
  rw [Nat.add_right_comm, p]

theorem avgConst (p : Per g N) (h : N∣d) (t : Nat) :
    avg g N d t = (N : Int)*g t := by
  rw [←const]
  exact ext (fun i _ => mulPer (perDvd p h) i t)

theorem avgCancel (p : Per g N)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (z : ∀ t, isum (fun k => g (t+324*k)) 809 = 0)
    (h : d.gcd N ∣ 324) (t : Nat) : avg g N d t = 0 := by
  have _ := tri
  have r := swap (fun i k => g (t+d*i+324*k)) N 809
  simp only [z,const,Int.mul_zero] at r
  have h1 : isum (fun k => avg g N d t) 809 = 0 := by
    refine Eq.trans (ext ?_) r.symm
    intro k _
    rw [←mulPer (perDvd (avgPer p d) h) k t]
    exact ext (fun i _ => by rw [Nat.add_right_comm])
  rw [const] at h1
  omega

theorem avgTri (p : Per g N) (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (h : d.gcd N ∣ 87372) (t : Nat) : avg g N d t = 0 := by
  have e := perDvd (avgPer p d) h
  have h1 : avg g N d t+avg g N d (t+87372)+avg g N d (t+174744) = 0 := by
    unfold avg
    rw [←add,←add]
    refine Eq.trans (ext (g:=fun _ => 0) ?_) (by simp [const])
    intro i _
    rw [Nat.add_right_comm t 87372, Nat.add_right_comm t 174744,tri]
  rw [show t+174744=t+87372+87372 by omega,e (t+87372),e t] at h1
  omega

theorem avgNeg (p : Per g N) (neg : ∀ t, g (t+m) = -g t)
    (h : d.gcd N ∣ m) (t : Nat) : avg g N d t = 0 := by
  have h1 : avg g N d t+avg g N d (t+m) = 0 := by
    unfold avg
    rw [←add]
    refine Eq.trans (ext (g:=fun _ => 0) ?_) (by simp [const])
    intro i _
    rw [Nat.add_right_comm t m,neg]
    simp;omega
  rw [perDvd (avgPer p d) h] at h1
  omega

theorem prime809 : PrimeDiv 809 := by
  have h : ∀ i : Fin 29, i.val∣809 → i.val=1 := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i hi
  by_cases sm : i<29
  · exact .inl (h ⟨i,sm⟩ hi)
  obtain ⟨k,hk⟩ := hi
  have lk : k<29 := by
    have B := Nat.mul_le_mul_right k (show 29≤i by omega)
    omega
  have eq : k=1 := h ⟨k,lk⟩ ⟨i,hk.trans (Nat.mul_comm i k)⟩
  rw [eq,Nat.mul_one] at hk
  exact .inr hk.symm

theorem active809 {a : Nat → Nat} {b : Nat → Bool} (per : ∀ t, b (t+262116)=b t)
    (til : ∀ t, Net.sum (fun i => (b (t+a i)).toNat) 18 = 1)
    {t u i j : Nat} (hi : i<18) (hj : j<18) (x : b (t+a i)=true) (y : b (u+a j)=true)
    (h : t%324=u%324) : a i%809=a j%809 := by
  refine active_aux per til ?_ hi hj x y h
  intro d hd
  refine descend prime809 (by decide : 809^1 ∣ 262116) (Nat.gcd_dvd_right _ _) ?_
  intro e
  have u : 809 ∣ 6*d := Nat.dvd_trans e (Nat.gcd_dvd_left _ _)
  exact hd (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Coprime 809 6).dvd_of_dvd_mul_left u))

end Mixed
#print axioms Mixed.active809

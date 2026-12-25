import Sands

/-! An elementary multiplier proof for cyclic tilings.
    All counts are ordinary natural numbers. -/
namespace Multiplier
open Tracks Gray06E Gray06F
variable {n N p q r : Nat} {a : Nat → Nat} {b : Nat → Bool}

def choose : Nat → Nat → Nat
| 0, 0 => 1
| 0, _+1 => 0
| _+1, 0 => 1
| k+1, i+1 => choose k i + choose k (i+1)

theorem ch0 (k : Nat) : choose k 0 = 1 := by cases k <;> rfl
theorem above {k i} (h : k<i) : choose k i = 0 := by
  induction k generalizing i with
  | zero => cases i with | zero => omega | succ i => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i => rw [choose, ih (i:=i) (by omega), ih (by omega)]
theorem diagonal (k) : choose k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choose,ih,above (by omega)]
theorem weighted (k i) : (i+1) * choose (k+1) (i+1) = (k+1)*choose k i := by
  induction k generalizing i with
  | zero => cases i with
    | zero => rfl
    | succ i => rw [above (by omega),above (by omega),Nat.mul_zero,Nat.mul_zero]
  | succ k ih =>
    cases i with
    | zero =>
      rw [show choose (k+1+1) (0+1) = choose (k+1) 0 + choose (k+1) (0+1) from rfl,ch0,Nat.one_mul,Nat.mul_one]
      have z := ih 0
      rw [Nat.one_mul,ch0,Nat.mul_one] at z
      omega
    | succ i =>
      have u := ih i
      have v := ih (i+1)
      rw [choose,Nat.mul_add, v,Nat.succ_mul (i+1),u]
      rw [Nat.succ_mul (k+1),choose,Nat.mul_add]
      omega

theorem prime_cop (hq : PrimeDiv q) (h : ¬ q ∣ n) : q.Coprime n := by
  rcases hq.2 _ (Nat.gcd_dvd_left q n) with u|u
  · exact u
  · exact False.elim (h (u ▸ Nat.gcd_dvd_right q n))
theorem middle (hq : PrimeDiv q) {i} (hi : 0<i) (l : i<q) : q ∣ choose q i := by
  apply (prime_cop hq (n:=i) (fun h => Nat.not_le.mpr l (Nat.le_of_dvd hi h))).dvd_of_dvd_mul_left
  cases q with
  | zero => omega
  | succ q =>
    cases i with
    | zero => omega
    | succ i => exact ⟨_, weighted q i⟩

theorem cntFront (f : Nat → Nat) (k : Nat) :
    cnt f (k+1) = f 0 + cnt (fun i => f (i+1)) k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [cnt,ih,cnt,Nat.add_assoc]

def expand (k : Nat) (f : Nat → Nat) := cnt (fun i => choose k i * f i) (k+1)
theorem expand_add (k : Nat) (f g : Nat → Nat) :
    expand k (fun i => f i + g i) = expand k f + expand k g := by
  simp only [expand,Nat.mul_add,cntAdd]
theorem expand_succ (k : Nat) (f : Nat → Nat) :
    expand (k+1) f = expand k (fun i => f (i+1)) + expand k f := by
  unfold expand
  rw [cntFront]
  simp only [choose, Nat.add_mul, cntAdd]
  have h : cnt (fun i => choose k (i+1)*f (i+1)) (k+1) =
      cnt (fun i => choose k (i+1)*f (i+1)) k := by
    rw [cnt,above (by omega),Nat.zero_mul,Nat.add_zero]
  rw [h,cntFront (fun i => choose k i * f i),ch0]
  omega

theorem cnt_dvd {f : Nat → Nat} (h : ∀ i, i<n → q ∣ f i) : q ∣ cnt f n := by
  induction n with
  | zero => exact Nat.dvd_zero _
  | succ n ih =>
    rw [cnt]
    exact Nat.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem ends (hq : PrimeDiv q) (f : Nat → Nat) :
    expand q f % q = (f 0 + f q) % q := by
  have l := hq.1
  cases q with
  | zero => omega
  | succ q =>
    unfold expand
    rw [cnt,diagonal,cntFront,ch0,Nat.one_mul,Nat.one_mul]
    have d := cnt_dvd (n:=q) (q:=q+1) (f:=fun i => choose (q+1) (i+1) * f (i+1))
      (fun i hi => Nat.dvd_mul_right_of_dvd (middle hq (by omega) (by omega)) _)
    rw [Nat.add_mod, Nat.add_mod (f 0),Nat.mod_eq_zero_of_dvd d,Nat.add_zero,←Nat.add_mod,Nat.mod_add_mod]

def step (a : Nat → Nat) (n : Nat) (f : Nat → Nat) (t : Nat) :=
  cnt (fun i => f (t+a i)) n

def iter (a : Nat → Nat) (n : Nat) (f : Nat → Nat) : Nat → Nat → Nat
| 0 => f
| k+1 => step a n (iter a n f k)

theorem cntFactor (k m : Nat) (f : Nat → Nat) :
    cnt (fun i => m * f i) k = m * cnt f k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [cnt,ih,cnt,Nat.mul_add]

theorem iter_succ (a : Nat → Nat) (n : Nat) (f : Nat → Nat) (k t : Nat) :
    iter a (n+1) f k t =
    expand k (fun i => iter a n f (k-i) (t+i*a n)) := by
  induction k generalizing t with
  | zero => simp [iter,expand,cnt,ch0]
  | succ k ih =>
    rw [iter,step,cnt,ih,expand_succ]
    have h : cnt (fun j => iter a (n+1) f k (t+a j)) n =
        expand k (fun i => iter a n f (k+1-i) (t+i*a n)) := by
      simp only [ih,expand]
      rw [exchange]
      apply cntEq
      intro i hi
      rw [cntFactor,show k+1-i=k-i+1 by omega,iter,step]
      apply congrArg _
      exact cntEq (fun j _ => by rw [Nat.add_right_comm])
    rw [h,Nat.add_comm]
    apply congrArg (fun x => x + _)
    unfold expand
    apply cntEq
    intro i hi
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_sub_add_right,Nat.add_right_comm t (a n),Nat.add_assoc]

theorem frobenius (hq : PrimeDiv q) (a : Nat → Nat) (n : Nat) (f : Nat → Nat) (t : Nat) :
    iter a n f q t % q = step (fun i => q*a i) n f t % q := by
  induction n with
  | zero =>
    have h := hq.1
    cases q with
    | zero => omega
    | succ q => rfl
  | succ n ih =>
    rw [iter_succ,ends hq,Nat.sub_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_self,iter,step,cnt,
        Nat.add_mod,ih,←Nat.add_mod]
    rfl

theorem cntStrict {f g : Nat → Nat} (h : ∀ i, i<n → f i ≤ g i) (eq : cnt f n = cnt g n) :
    ∀ i, i<n → f i = g i := by
  have le (m) (hm : m≤n) : cnt f m ≤ cnt g m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [cnt,cnt];exact Nat.add_le_add (ih (by omega)) (h m hm)
  induction n with
  | zero => intros;omega
  | succ n ih =>
    have a := le n (by omega)
    have z := h n (by omega)
    rw [cnt,cnt] at eq
    intro i hi
    by_cases b : i=n
    · subst i; omega
    exact ih (fun j hj => h j (by omega)) (by omega) (fun m hm => le m (by omega)) i (by omega)

theorem exact_hit (f : Nat → Bool) :
    cnt (fun i => (f i).toNat) n = 1 ↔
    ∃ i, i<n ∧ f i=true ∧ ∀ j, j<n → f j=true → i=j := by
  constructor
  · intro h
    have ex : ∃ i, i<n ∧ f i=true := by
      apply Classical.byContradiction
      intro he
      have e : cnt (fun i => (f i).toNat) n = cnt (fun _ => 0) n := by
        apply cntEq
        intro i hi
        cases eq : f i with
        | true => exact False.elim (he ⟨i,hi,eq⟩)
        | false => rfl
      rw [cntConst,Nat.mul_zero] at e;omega
    obtain ⟨i,hi,hf⟩ := ex
    refine ⟨i,hi,hf,?_⟩
    intro j hj fj
    have u := cntStrict (f:=fun m => if i=m then 1 else 0) (g:=fun m => (f m).toNat)
      (fun m _ => by by_cases e : i=m
                     · subst m; simp [hf]
                     · simp [e]) ((cntOne hi).trans h.symm) j hj
    simpa [fj] using u
  rintro ⟨i,hi,hf,h⟩
  rw [←cntOne hi]
  apply cntEq
  intro j hj
  cases e : f j with
  | true => simp [h j hj e]
  | false => simp [show i≠j from fun u => by subst i;rw [e] at hf; contradiction]

theorem tile_eq : Tiles n a b ↔ ∀ t, step a n (fun i => (b i).toNat) t = 1 :=
  forall_congr' fun t => (exact_hit (fun i => b (t+a i))).symm

theorem total (per : Per b N) (a : Nat → Nat) (n) :
    cnt (step a n (fun i => (b i).toNat)) N = n * cnt (fun i => (b i).toNat) N := by
  unfold step
  rw [exchange,←cntConst]
  apply cntEq
  intro i _
  exact cntShift (f:=fun i => (b i).toNat) (fun t => by simp only [per t]) _

theorem constIter (tile : Tiles n a b) (k t) :
    iter a n (fun i => (b i).toNat) (k+1) t = n^k := by
  induction k generalizing t with
  | zero => exact tile_eq.mp tile t
  | succ k ih =>
    rw [iter,step]
    simp only [ih,cntConst,Nat.pow_succ,Nat.mul_comm n]

theorem prime_dilate (hn : 0<N) (hq : PrimeDiv q) (cop : q.Coprime n) (per : Per b N)
    (tile : Tiles n a b) : Tiles n (fun i => q*a i) b := by
  let f := fun i => (b i).toNat
  let d := fun i => q*a i
  have le (t) : 1 ≤ step d n f t := by
    by_cases z : step d n f t = 0
    · have u := frobenius hq a n f t
      change _ = step d n f t % q at u
      rw [z,Nat.zero_mod] at u
      have l := hq.1
      cases q with
      | zero => omega
      | succ q =>
        rw [constIter tile] at u
        have h := (cop.pow_right q).eq_one_of_dvd (Nat.dvd_of_mod_eq_zero u)
        omega
    omega
  have eq : cnt (fun _ => 1) N = cnt (step d n f) N := by
    rw [total per d,←total per a]
    exact cntEq (fun t _ => (tile_eq.mp tile t).symm)
  apply tile_eq.mpr
  intro t
  have e := cntStrict (fun t _ => le t) eq
  have pd : Per (step d n f) N := by
    intro t
    exact cntEq (fun i _ => by simp only [f,Nat.add_right_comm t N,per (t+d i)])
  rw [←modPer pd t]
  exact (e _ (Nat.mod_lt _ hn)).symm

theorem dilate (hn : 0<N) (cop : q.Coprime n) (pos : 0<q) (per : Per b N)
    (tile : Tiles n a b) : Tiles n (fun i => q*a i) b := by
  induction q using Nat.strongRecOn generalizing a with
  | ind q ih =>
    by_cases eq : q=1
    · simpa [eq]
    by_cases pr : PrimeDiv q
    · exact prime_dilate hn pr cop per tile
    have h : ∃ d, d∣q ∧ d≠1 ∧ d≠q := by
      apply Classical.byContradiction;intro he
      exact pr ⟨by omega, fun d hd => by
        by_cases u : d=1
        · exact .inl u
        exact .inr (Classical.byContradiction (fun v => he ⟨d,hd,u,v⟩))⟩
    obtain ⟨d,⟨k,e⟩,u,v⟩ := h
    have hd : 0<d := Nat.pos_of_dvd_of_pos ⟨k,e⟩ pos
    have hk : 0<k := Nat.pos_of_dvd_of_pos ⟨d,e.trans (Nat.mul_comm d k)⟩ pos
    have l := Nat.le_of_dvd pos (show d∣q from ⟨k,e⟩)
    have lk := Nat.mul_lt_mul_of_pos_right (show 1<d by omega) hk
    rw [Nat.one_mul,←e] at lk
    rw [e] at cop ⊢
    simp only [Nat.mul_assoc]
    exact ih d (by omega) cop.coprime_mul_right hd (ih k lk cop.coprime_mul_left hk tile)
end Multiplier

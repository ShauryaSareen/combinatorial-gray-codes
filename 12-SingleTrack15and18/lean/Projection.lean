import Bounds
import Wave

/-!
Projection loss for arbitrarily many observations. We need only that each
binary form has a pivot not used by any other form. In particular any
collection of disjoint nonempty supports suffices, and supports need not
cover all coordinates. Counting uses rectangular double sums and no
library beyond the elementary checker and Init.
-/
namespace Proj
open Net

set_option maxHeartbeats 3000000

theorem sums_eq {m : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < m → f i = g i) : sum f m = sum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum, sum, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sums_le {m d : Nat} {f : Nat → Nat}
    (h : ∀ i, i < m → f i ≤ d) : sum f m ≤ m*d := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [sum, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem sums_scale (f : Nat → Nat) (m d : Nat) :
    sum (fun i => f i * d) m = sum f m * d := by
  induction m with
  | zero => simp [sum]
  | succ m ih => rw [sum, ih, sum, Nat.add_mul]

theorem sums_shift (f : Nat → Nat) (m n : Nat) :
    sum f (m+n) = sum f m + sum (fun i => f (i+m)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [← Nat.add_assoc, sum, ih, sum, Nat.add_comm n m, Nat.add_assoc]

theorem sums_repeat {f : Nat → Nat} {s : Nat} (h : ∀ i, f (i+s)=f i) (r : Nat) :
    sum f (s*r) = sum f s * r := by
  induction r with
  | zero => simp [sum]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm, sums_shift, show (fun i => f (i+s)) = f from funext h, ih,
      Nat.mul_succ, Nat.add_comm]

theorem find_hit {m : Nat} {f : Nat → Nat}
    (b : ∀ i, i<m → f i ≤ 1) (h : sum f m = 1) : ∃ i, i<m ∧ f i=1 := by
  apply Classical.byContradiction
  intro e
  have z : sum f m = m*0 := by
    apply total
    intro i hi
    have h0 := b i hi
    have : f i≠1 := fun x => e ⟨i,hi,x⟩
    omega
  omega

theorem box {m a d : Nat} (allow : Nat → Bool) (name : Nat → Nat → Nat)
    (b : ∀ i, i<m → ∀ j, j<a → name i j<d)
    (inj : ∀ i, i<m → allow i → ∀ j, j<a → ∀ u, u<m → allow u → ∀ v, v<a →
      name i j = name u v → i=u ∧ j=v) :
    sum (fun i => (allow i).toNat) m * a ≤ d := by
  let cell := fun i j y => if allow i ∧ name i j = y then 1 else 0
  have low (i j y : Nat) : cell i j y ≤ 1 := by simp only [cell]; split <;> decide
  have right (y : Nat) (_ : y<d) : sum (fun i => sum (fun j => cell i j y) a) m ≤ 1 := by
    apply unique
    · intro i hi
      apply unique (fun j _ => low i j y)
      intro j v hj hv g f
      simp [cell] at g f
      exact (inj i hi g.1 j hj i hi f.1 v hv (g.2.trans f.2.symm)).2
    · intro i u hi hu g f
      obtain ⟨j,hj,e⟩ := find_hit (fun j _ => low i j y) g
      obtain ⟨v,hv,l⟩ := find_hit (fun j _ => low u j y) f
      simp [cell] at e l
      exact (inj i hi e.1 j hj u hu l.1 v hv (e.2.trans l.2.symm)).1
  have left (i : Nat) (hi : i<m) :
      sum (fun y => sum (fun j => cell i j y) a) d = (allow i).toNat*a := by
    rw [swap (fun y j => cell i j y), Nat.mul_comm]
    apply total
    intro j hj
    cases e : allow i with
    | false => simp [cell,e]; exact (total (k:=0) (by simp)).trans (by simp)
    | true =>
      apply one (b i hi j hj) (by simp [cell,e]) (fun y _ => low i j y)
      intro y _ h; simp [cell,e] at h; exact h.symm
  have h := sumle right
  rw [swap (fun y i => sum (fun j => cell i j y) a), sums_eq left, sums_scale] at h
  exact h

def xorSum (n : Nat) (m a : Nat → Bool) : Bool :=
  decide (sum (fun i => if m i then (a i).toNat else 0) n % 2 = 1)

def changes (n : Nat) (m : Nat → Bool) (w : Nat → Nat → Bool) (t : Nat) :=
  sum (fun i => if m i then (w t i != w (t+1) i).toNat else 0) n

theorem xor_sum_rule (n : Nat) (m a b : Nat → Bool) :
    xorSum n m (fun i => a i ^^ b i) = (xorSum n m a ^^ xorSum n m b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (y : Nat → Bool) : xorSum (n+1) m y =
         (xorSum n m y ^^ (m n && y n)) := by
      have aux (x : Nat) (a b : Bool) :
          decide ((x + if a then b.toNat else 0)%2=1) =
          (decide (x%2=1) ^^ (a && b)) := by
        by_cases h : x%2=1
        · have c : (x+1)%2 ≠ 1 := by omega
          cases a <;> cases b <;> simp [h,c]
        · have c : (x+1)%2 = 1 := by omega
          cases a <;> cases b <;> simp [h,c]
      exact aux _ _ _
    rw [step,step,step,ih]
    cases m n <;> cases a n <;> cases b n <;> simp

theorem odd_period {P r s : Nat} (hs : P=s*r) (hr : r%2=1) {f : Nat → Bool}
    (p : ∀ t, f (t+P)=f t) (h : Wave.Period (Wave.diff f) s) : ∀ t, f (t+s)=f t := by
  have two (t : Nat) : f (t+s+s)=f t := by
    have a := (Wave.shift f s h (t+s)).trans (Wave.shift f s h t).symm
    cases z : f (t+s+s) <;> cases y : f (t+s) <;> cases x : f t <;> simp_all
  have many (t j : Nat) : f (t+s*(2*j))=f t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.mul_add, Nat.mul_two, ← Nat.add_assoc, ← Nat.add_assoc, two, ih]
  intro t
  have e := p t
  rw [hs, show r = 2*(r/2)+1 by omega, Nat.mul_add, Nat.mul_one,
      show t+(s*(2*(r/2))+s)=t+s+s*(2*(r/2)) by omega,many] at e
  exact e

theorem period_xor {n P r s : Nat} {w : Nat → Nat → Bool} {m : Nat → Bool}
    (hs : P=s*r) (hr : r%2=1) (per : ∀ t i, i<n → w (t+P) i=w t i)
    (h : ∀ t, changes n m w (t+s)=changes n m w t) :
    ∀ t, xorSum n m (w (t+s))=xorSum n m (w t) := by
  apply odd_period (f:=fun t => xorSum n m (w t)) hs hr
  · intro t; simp only [xorSum]
    have z := sums_eq (m:=n)
      (f:=fun i => if m i then (w (t+P) i).toNat else 0)
      (g:=fun i => if m i then (w t i).toNat else 0) (fun i hi => by simp only [per t i hi])
    rw [z]
  · have d (t : Nat) : Wave.diff (fun u => xorSum n m (w u)) t =
        decide (changes n m w t % 2=1) := by
      change (xorSum n m (w t) ^^ xorSum n m (w (t+1))) = _
      rw [← xor_sum_rule]
      rfl
    intro t; rw [d, d, h]


/-- Auxiliary bit mask at an input position, defined by summing contributions
of all pivots pointing to that position. In applications there is at most one. -/
def flips (k : Nat) (piv : Nat → Nat) (x i : Nat) : Bool :=
  decide (sum (fun j => if piv j=i then (x.testBit j).toNat else 0) k % 2 = 1)

theorem flips_ok {n k : Nat} {mask : Nat → Nat → Bool} {piv : Nat → Nat}
    (hp : ∀ j, j<k → piv j<n ∧ ∀ l, l<k → mask l (piv j)=decide (l=j))
    (j : Nat) (hj : j<k) (x : Nat) : xorSum n (mask j) (flips k piv x) = x.testBit j := by
  let F := fun i => if mask j i then (flips k piv x i).toNat else 0
  let G := fun i l => if piv l=i then (x.testBit l).toNat else 0
  have restricted (i : Nat) (hi : mask j i) :
      ∀ l, l<k → piv l=i → j=l := by
    intro l hl h
    have q := (hp l hl).2 j hj
    rw [h,hi] at q
    exact of_decide_eq_true q.symm
  have sole (i : Nat) (hi : mask j i) (w : i≠piv j ∨ x.testBit j=false) :
      F i=0 := by
    have t : sum (G i) k = k*0 := by
      apply total
      intro l hl
      by_cases b : piv l=i
      · have e := restricted i hi l hl b
        subst l
        have t : x.testBit j=false := w.resolve_left (by exact fun nn => nn b.symm)
        simp [G,t]
      · simp [G,b]
    change sum (fun l => if piv l=i then (x.testBit l).toNat else 0) k = k*0 at t
    simp [F,flips,t]
  change decide (sum F n % 2 = 1) = _
  cases e : x.testBit j with
  | false =>
    have t : sum F n = n*0 := by
      apply total
      intro i _
      by_cases m : mask j i
      · exact sole i m (.inr e)
      · simp [F,m]
    simp [t]
  | true =>
    have m : mask j (piv j) := by simp [(hp j hj).2 j hj]
    have t : sum (G (piv j)) k=1 := by
      apply one hj (by simp [G,e])
      · intro l _; dsimp [G]; split
        · exact Bool.toNat_le _
        · decide
      · intro l hl z
        have h : piv l=piv j := by
          by_cases y : piv l=piv j
          · exact y
          · simp [G,y] at z
        exact (restricted (piv j) m l hl h).symm
    have u : sum F n = 1 := by
      apply one (hp j hj).1
      · change sum (fun l => if piv l=piv j then (x.testBit l).toNat else 0) k=1 at t
        simp [F,m,flips,t]
      · intro l _; dsimp [F]; split
        · exact Bool.toNat_le _
        · decide
      · intro i _ z
        by_cases y : i=piv j
        · exact y
        by_cases b : mask j i
        · rw [sole i b (.inl y)] at z; contradiction
        · simp [F,b] at z
    simp [u]

def key (n k : Nat) (mask : Nat → Nat → Bool) (a : Nat → Bool) :=
  enc (fun j => xorSum n (mask j) a) k

theorem fiber_cap {n k P : Nat} {w : Nat → Nat → Bool}
    (mask : Nat → Nat → Bool) (piv : Nat → Nat)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (hp : ∀ j, j<k → piv j<n ∧ ∀ l, l<k → mask l (piv j)=decide (l=j))
    (c : Nat) :
    sum (fun t => (decide (key n k mask (w t)=c)).toNat) P * 2^k ≤ 2^n := by
  let alt := fun t x i => w t i ^^ flips k piv x i
  apply box _ (fun t x => enc (alt t x) n) (fun _ _ _ _ => small _ _)
  intro t ht et x hx u hu eu y hy a
  have ab := agree _ _ _ a
  have h : key n k mask (w t) = key n k mask (w u) :=
    (of_decide_eq_true et).trans (of_decide_eq_true eu).symm
  have q : x=y := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<k
    · have e : xorSum n (mask i) (alt t x) = xorSum n (mask i) (alt u y) := by
        unfold xorSum
        have z := sums_eq (m:=n)
          (f:=fun l => if mask i l then (alt t x l).toNat else 0)
          (g:=fun l => if mask i l then (alt u y l).toNat else 0)
          (fun l hl => by simp only [ab l hl])
        rw [z]
      unfold key at h
      have eq : xorSum n (mask i) (w t) = xorSum n (mask i) (w u) := agree _ _ _ h i hi
      dsimp only [alt] at e
      rw [xor_sum_rule,xor_sum_rule,flips_ok hp i hi,flips_ok hp i hi,eq] at e
      cases z : xorSum n (mask i) (w u) <;> simp [z] at e <;> exact e
    · have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx b),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy b)]
  subst y
  refine ⟨sep t u ht hu ?_,rfl⟩
  intro i hi
  have ai := ab i hi
  cases z : flips k piv x i <;> simp [alt,z] at ai <;> exact ai


theorem enc_eq {k : Nat} {a b : Nat → Bool}
    (h : ∀ i, i<k → a i=b i) : enc a k=enc b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [enc,enc,ih (fun i hi => h i (by omega)),h k (by omega)]

/-- Projection via arbitrary disjoint supports (or a pivot-identity submatrix)
of the row-coordinate incidence matrix. Each mask's time signal of transition
counts is assumed periodic at stride s with odd repetition count r. -/
theorem bound {n k P r s : Nat} {w : Nat → Nat → Bool}
    (mask : Nat → Nat → Bool) (piv : Nat → Nat)
    (hs : P=s*r) (hr : r%2=1)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (per : ∀ t i, i<n → w (t+P) i=w t i)
    (hp : ∀ j, j<k → piv j<n ∧ ∀ l, l<k → mask l (piv j)=decide (l=j))
    (period : ∀ j, j<k → ∀ t, changes n (mask j) w (t+s)=changes n (mask j) w t) :
    P ≤ 2^k * (2^n / (2^k*r) * r) := by
  let e := fun c t => (decide (key n k mask (w t) = c)).toNat
  have upper (c) (_ : c<2^k) :
      sum (e c) P ≤ 2^n/(2^k*r)*r := by
    have rep : ∀ t, e c (t+s)=e c t := by
      intro t
      have q : key n k mask (w (t+s))=key n k mask (w t) :=
        enc_eq (fun j hj => period_xor hs hr per (period j hj) t)
      simp only [e,q]
    have h : sum (e c) P * 2^k ≤ 2^n := fiber_cap mask piv sep hp c
    have f : sum (e c) P = sum (e c) s*r := hs ▸ sums_repeat rep r
    rw [f] at h ⊢
    apply Nat.mul_le_mul_right
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))).2
    rwa [Nat.mul_comm (2^k) r, ← Nat.mul_assoc]
  have lower (t) (_ : t<P) : sum (fun c => e c t) (2^k) = 1 := by
    apply one (small (fun j => xorSum n (mask j) (w t)) k)
    · simp [e,key]
    · intro i _; exact Bool.toNat_le _
    · intro i _ h; simp [e] at h; exact h.symm
  have z := sums_le upper
  rw [swap e,total lower,Nat.mul_one] at z
  exact z

theorem loss {n k P r : Nat} (hk : k≤n)
    (h : P ≤ 2^k * (2^n / (2^k*r) * r)) :
    P + 2^k*(2^(n-k)%r) ≤ 2^n := by
  have p : 2^n=2^k*2^(n-k) := by rw [← Nat.pow_add,Nat.add_sub_of_le hk]
  have d : 2^n / (2^k*r) = 2^(n-k)/r := by
    rw [← Nat.div_div_eq_div_mul,p,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [d] at h
  exact Nat.le_trans (Nat.add_le_add_right h _) (by
    rw [←Nat.mul_add,Nat.mul_comm _ r,Nat.add_comm _ (_%r),Nat.mod_add_div,p]; exact Nat.le_refl _)

theorem forbidden18 {k r : Nat}
    (cases18 : (k=3 ∧ r=809) ∨ (k=3 ∧ r=9) ∨ (k=5 ∧ r=3) ∨ (k=9 ∧ r=3))
    (h : 262116 ≤ 2^k * (2^18 / (2^k*r) * r)) : False := by
  rcases cases18 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

end Proj
#check @Proj.bound
#print axioms Proj.bound
#print axioms Proj.loss
#print axioms Proj.forbidden18

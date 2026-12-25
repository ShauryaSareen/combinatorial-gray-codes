import Std

namespace Tracks

abbrev Signal := Nat → Bool
abbrev Rows := Nat → Nat → Bool

def change (f : Signal) (t : Nat) := f t ^^ f (t+1)

def One (n : Nat) (r : Rows) : Prop :=
  ∀ t, ∃ i, i < n ∧ change (fun u => r u i) t = true ∧
    ∀ j, j < n → change (fun u => r u j) t = true → i = j

def Separated (n P : Nat) (r : Rows) : Prop :=
  ∀ t u, (∀ i, i < n → r t i = r u i) → t % P = u % P

structure Code (n P : Nat) where
  pos : 0 < P
  f : Signal
  a : Nat → Nat
  per : ∀ t, f (t+P) = f t
  one : One n (fun t i => f (t + a i))
  sep : Separated n P (fun t i => f (t + a i))

variable {n P : Nat}

theorem shiftedChange (f : Signal) (a t : Nat) :
    change (fun u => f (u+a)) t = change f (t+a) := by
  simp only [change, show t+1+a=t+a+1 by omega]

theorem offset_iff (f : Signal) (a b : Nat) :
    (∀ t, change f (t+a) = change f (t+b)) ↔
    ∃ z : Bool, ∀ t, f (t+a) = (f (t+b) ^^ z) := by
  constructor
  · intro h
    refine ⟨f a ^^ f b, ?_⟩
    intro t
    induction t with
    | zero => simp only [Nat.zero_add]; cases f a <;> cases f b <;> rfl
    | succ t ih =>
      have he := h t
      unfold change at he
      rw [show t.succ+a=t+a+1 by omega, show t.succ+b=t+b+1 by omega]
      rw [ih] at he
      generalize f (t+b) = u, (f a ^^ f b) = v, f (t+a+1) = w, f (t+b+1) = x at *
      cases u <;> cases v <;> cases w <;> cases x <;> simp_all
  · rintro ⟨z,h⟩ t
    rw [← shiftedChange, ← shiftedChange]
    simp only [change,h]
    cases z <;> cases f (t+b) <;> cases f (t+1+b) <;> rfl

def cnt (f : Nat → Nat) : Nat → Nat
| 0 => 0
| j+1 => cnt f j + f j

theorem cntEq {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    cnt f k = cnt g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cnt,cnt, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem cntConst (k a : Nat) : cnt (fun _ => a) k = k*a := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => simp [cnt, ih, Nat.succ_mul]

theorem cntAdd (k : Nat) (f g : Nat → Nat) :
    cnt (fun i => f i + g i) k = cnt f k + cnt g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cnt, ih]; omega

theorem exchange (n m : Nat) (f : Nat → Nat → Nat) :
    cnt (fun i => cnt (f i) m) n = cnt (fun j => cnt (fun i => f i j) n) m := by
  induction n with
  | zero => simp [cnt, cntConst]
  | succ n ih =>
    simp only [cnt, ih]
    rw [cntAdd]

theorem cntOne {k i : Nat} (hi : i < k) :
    cnt (fun j => if i = j then 1 else 0) k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [cnt]
    by_cases h : i = k
    · have hz : cnt (fun j => if i = j then 1 else 0) k = cnt (fun _ => 0) k :=
        cntEq (by intro j hj; simp [show i ≠ j by omega])
      rw [hz,cntConst]; simp [h]
    · simp [ih (by omega),h]

theorem cntShift {f : Nat → Nat} (hp : ∀ t, f (t+P) = f t) (a : Nat) :
    cnt (fun t => f (t+a)) P = cnt f P := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e (k : Nat) : cnt (fun t => f (t+(a+1))) k + f a =
        cnt (fun t => f (t+a)) k + f (a+k) := by
      induction k with
      | zero => simp [cnt]
      | succ k hk =>
        rw [cnt,cnt,show k+(a+1)=a+(k+1) by omega,show k+a=a+k by omega]
        omega
    specialize e P
    rw [hp,ih] at e
    omega

def weight (f : Signal) (i : Nat) := (change f i).toNat

theorem countPeriod (C : Code n P) : P = n * cnt (weight C.f) P := by
  let g := fun t i => weight C.f (t+C.a i)
  have h1 : ∀ t, cnt (g t) n = 1 := by
    intro t
    obtain ⟨i,hi,hf,hu⟩ := C.one t
    rw [← cntOne hi]
    apply cntEq
    intro j hj
    unfold g weight
    rw [← shiftedChange]
    by_cases e : i = j
    · subst j; simp [hf]
    · have hne := mt (hu j hj) e
      simp [hne,e]
  have h2 (i : Nat) : cnt (fun t => g t i) P = cnt (weight C.f) P := by
    apply cntShift (f := weight C.f)
    intro t
    simp only [weight,change,show t+P+1=t+1+P by omega,C.per]
  have q := exchange P n g
  simp only [h1,h2,cntConst,Nat.mul_one] at q
  exact q

theorem countParity (f : Signal) (k : Nat) :
    cnt (weight f) k % 2 = (f 0 ^^ f k).toNat := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt, Nat.add_mod, ih]
    unfold weight change
    cases f 0 <;> cases f k <;> cases f (k+1) <;> rfl

theorem periodDiv (C : Code n P) : 2*n ∣ P := by
  have he := countParity C.f P
  have h0 := C.per 0
  simp only [Nat.zero_add] at h0
  simp [h0] at he
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero he
  refine ⟨q, ?_⟩
  calc
    P = n * cnt (weight C.f) P := countPeriod C
    _ = 2*n*q := by rw [hq, ← Nat.mul_assoc, Nat.mul_comm n 2]

theorem least (C : Code n P) (a : Nat) (h : ∀ t, C.f (t+a) = C.f t) : P ∣ a := by
  apply Nat.dvd_of_mod_eq_zero
  have e := C.sep a 0 (by
    intro i _
    simp only [Nat.zero_add, Nat.add_comm a, h])
  simpa using e

theorem transitionPeriod (C : Code n P) (a : Nat)
    (h : ∀ t, change C.f (t+a) = change C.f t) :
    (P ∣ a ∧ ∀ t, C.f (t+a) = C.f t) ∨
    (P ∣ 2*a ∧ ¬ P ∣ a ∧ ∀ t, C.f (t+a) = !C.f t) := by
  obtain ⟨z,hz⟩ := (offset_iff C.f a 0).mp h
  cases z with
  | false =>
    simp at hz
    exact Or.inl ⟨least C a hz, hz⟩
  | true =>
    simp at hz
    right
    refine ⟨least C _ ?_, ?_, hz⟩
    · intro t
      rw [Nat.two_mul,← Nat.add_assoc,hz,hz]
      simp
    · rintro ⟨q,hq⟩
      have e (u : Nat) : C.f (P*u) = C.f 0 := by
        induction u with
        | zero => simp
        | succ u ih => rw [Nat.mul_succ,C.per,ih]
      have hn := hz 0
      rw [Nat.zero_add,hq,e] at hn
      cases hv : C.f 0 <;> simp [hv] at hn


theorem someChange (C : Code n P) (i : Nat) : ∃ t, change C.f (t+C.a i) = true := by
  obtain ⟨j,_,hj,_⟩ := C.one (C.a i)
  exact ⟨C.a j, by rw [shiftedChange,Nat.add_comm] at hj; exact hj⟩

theorem projectedInjective (C : Code n P) {i j : Nat} (hi : i<n) (hj : j<n)
    (h : ∀ t, change C.f (t+C.a i) = change C.f (t+C.a j)) : i=j := by
  obtain ⟨t,ht⟩ := someChange C i
  obtain ⟨u,_,_,hu⟩ := C.one t
  have a := hu i hi (by rw [shiftedChange]; exact ht)
  have b := hu j hj (by rw [shiftedChange,← h]; exact ht)
  exact a.symm.trans b

def Translation (C : Code n P) (d : Nat) (π : Nat → Nat) :=
  ∀ i, i < n → ∀ t, change C.f (t+(d+C.a i)) = change C.f (t+C.a (π i))

def Signed (C : Code n P) (d : Nat) (π : Nat → Nat) (z : Signal) :=
  ∀ i, i < n → ∀ t, C.f (t+d+C.a i) = (C.f (t+C.a (π i)) ^^ z i)

theorem signed_iff (C : Code n P) (d : Nat) (π : Nat → Nat) :
    Translation C d π ↔ ∃ z, Signed C d π z := by
  constructor
  · intro h
    refine ⟨fun i => C.f (d+C.a i) ^^ C.f (C.a (π i)), ?_⟩
    intro i hi t
    obtain ⟨v,hv⟩ := (offset_iff _ _ _).mp (h i hi)
    have a := hv 0
    simp only [Nat.zero_add] at a
    simp only [Nat.add_assoc,hv,a]
    cases v <;> cases C.f (C.a (π i)) <;> simp
  · rintro ⟨z,h⟩ i hi
    apply (offset_iff _ _ _).mpr
    exact ⟨z i, fun t => by rw [← Nat.add_assoc]; exact h i hi t⟩

theorem map_unique {C : Code n P} {d : Nat} {π ρ : Nat → Nat}
    (h : Translation C d π) (g : Translation C d ρ)
    {i : Nat} (hi : i<n) (hp : π i<n) (hr : ρ i<n) : π i = ρ i :=
  projectedInjective C hp hr (fun t => (h i hi t).symm.trans (g i hi t))

theorem shift_injective {C : Code n P} {d : Nat} {π : Nat → Nat}
    (h : Translation C d π) {i j : Nat} (hi : i<n) (hj : j<n)
    (he : π i = π j) : i=j := by
  obtain ⟨t,ht⟩ := someChange C (π i)
  obtain ⟨u,_,_,hu⟩ := C.one (t+d)
  have a := hu i hi (by rw [shiftedChange,Nat.add_assoc,h i hi]; exact ht)
  have b := hu j hj (by rw [shiftedChange,Nat.add_assoc,h j hj,← he]; exact ht)
  exact a.symm.trans b

theorem map_surjective {C : Code n P} {d : Nat} {π : Nat → Nat}
    (h : Translation C d π) (hp : ∀ i, i<n → π i<n)
    {j : Nat} (hj : j<n) : ∃ i, i<n ∧ π i = j := by
  obtain ⟨t,ht⟩ := someChange C j
  obtain ⟨i,hi,ha,_⟩ := C.one (t+d)
  rw [shiftedChange,Nat.add_assoc,h i hi] at ha
  obtain ⟨u,_,_,hu⟩ := C.one t
  exact ⟨i,hi,(hu (π i) (hp i hi) (by rw [shiftedChange]; exact ha)).symm.trans
    (hu j hj (by rw [shiftedChange]; exact ht))⟩

theorem perm_cnt {π : Nat → Nat} (hp : ∀ i, i<n → π i<n)
    (hin : ∀ i j, i<n → j<n → π i=π j → i=j)
    (hs : ∀ j, j<n → ∃ i, i<n ∧ π i=j) (f : Nat → Nat) :
    cnt (fun i => f (π i)) n = cnt f n := by
  let g := fun i j => if π i=j then f j else 0
  have aux (j v : Nat) (hj : j<n) : cnt (fun k => if j=k then v else 0) n = v := by
    have mul (r : Nat) : cnt (fun k => if j=k then v else 0) r =
        cnt (fun k => if j=k then 1 else 0) r * v := by
      induction r with
      | zero => simp [cnt]
      | succ r ih =>
        simp only [cnt, ih, Nat.add_mul]
        by_cases he : j=r <;> simp [he]
    rw [mul,cntOne hj,Nat.one_mul]
  calc
    _ = cnt (fun i => cnt (g i) n) n := by
      apply cntEq
      intro i hi
      conv => lhs; rw [← aux (π i) (f (π i)) (hp i hi)]
      apply cntEq
      intro j _
      unfold g
      by_cases h : π i=j <;> simp [h]
    _ = _ := by
      rw [exchange]
      apply cntEq
      intro j hj
      obtain ⟨i,hi,e⟩ := hs j hj
      conv => rhs; rw [← aux i (f j) hi]
      apply cntEq
      intro k hk
      have iff : π k=j ↔ i=k :=
        ⟨fun h => hin i k hi hk (e.trans h.symm), by rintro rfl; exact e⟩
      simp only [g,iff]

def pop (f : Signal) (k : Nat) := cnt (fun i => (f i).toNat) k

theorem popXor (f g : Signal) (k : Nat) :
    pop (fun i => f i ^^ g i) k % 2 = (pop f k + pop g k) % 2 := by
  unfold pop
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cnt]
    rw [Nat.add_mod,ih,← Nat.add_mod]
    cases f k <;> cases g k <;> simp <;> omega

def row (C : Code n P) (t : Nat) : Signal := fun i => C.f (t+C.a i)

theorem walkParity (C : Code n P) (t : Nat) :
    pop (row C t) n % 2 = (pop (row C 0) n+t)%2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨i,hi,hv,hu⟩ := C.one t
    have e : pop (fun k => row C t k ^^ row C (t+1) k) n = 1 := by
      conv => rhs; rw [← cntOne hi]
      apply cntEq
      intro j hj
      change (change (fun u => C.f (u+C.a j)) t).toNat = _
      by_cases h : i=j
      · subst j; simp [hv]
      · simp [h, mt (hu j hj) h]
    have he := popXor (row C t) (row C (t+1)) n
    rw [e] at he
    omega

theorem signedParity {C : Code n P} {d : Nat} {π : Nat → Nat} {z : Signal}
    (h : Signed C d π z) (hp : ∀ i, i<n → π i<n) :
    d % 2 = pop z n % 2 := by
  have ht := (signed_iff _ _ _).mpr ⟨_,h⟩
  have he := perm_cnt hp (fun _ _ hi hj => shift_injective ht hi hj)
    (fun _ hj => map_surjective ht hp hj) (fun j => (row C 0 j).toNat)
  let g := fun i => row C 0 (π i)
  have a : pop g n = pop (row C 0) n := he
  have b : pop (row C d) n = pop (fun i => g i ^^ z i) n := by
    apply cntEq
    intro i hi
    have e := h i hi 0
    simp only [Nat.zero_add] at e
    simp [row,g,e]
  have q := popXor g z n
  rw [← b,a,walkParity] at q
  omega

end Tracks

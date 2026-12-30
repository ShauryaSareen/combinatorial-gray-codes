import Regular
namespace Regular
abbrev stream (f : Nat → Bool) (P t : Nat) := f (t%P)
def mark (f : Nat → Bool) (P a t : Nat) :=
  stream f P (t+a) ^^ stream f P (t+1+a)

/-- Translation by b, reindexing by pi, and equality of change sequences
modulo the stabilizer. The grid wraps in the change quotient at r*n. -/
def Coset (n P : Nat) :=
  ∃ (f : Nat → Bool) (a : Nat → Nat) (r b : Nat) (pi : Nat → Nat),
    Track n P f a ∧ 0 < r ∧ r*n ∣ P ∧
    (∀ i, i<n → pi i<n) ∧ (∀ i j, i<n → j<n → pi i = pi j → i=j) ∧
    (∀ j, j<n → ∃ i, i<n ∧ pi i = j) ∧
    (∀ t, mark f P (r*n) t = mark f P 0 t) ∧
    (∀ i, i<n → ∀ t, mark f P (b+r*i) t = mark f P (a (pi i)) t)

theorem constantXor {f : Nat → Bool} {P u v : Nat}
    (h : ∀ t, mark f P u t = mark f P v t) :
    ∃ c, ∀ t, stream f P (t+u) = (stream f P (t+v) ^^ c) := by
  refine ⟨stream f P (0+u) ^^ stream f P (0+v),?_⟩
  intro t
  induction t with
  | zero => cases stream f P (0+u) <;> cases stream f P (0+v) <;> decide
  | succ t ih =>
    have d := h t
    unfold mark at d
    rw [ih] at d
    generalize (stream f P (0+u) ^^ stream f P (0+v)) = c at *
    change stream f P (t+1+u) = (stream f P (t+1+v) ^^ c)
    revert d
    cases stream f P (t+v) <;> cases c <;> cases stream f P (t+1+u) <;>
      cases stream f P (t+1+v) <;> decide

theorem shiftSize {n P : Nat} {f : Nat → Bool} {a : Nat → Nat} {d : Nat} {c : Bool}
    (track : Track n P f a) (pos : 0<d) (dvd : d ∣ P)
    (h : ∀ t, stream f P (t+d) = (stream f P t ^^ c)) :
    P=(if c then 2 else 1)*d := by
  have hp := track.1
  have le := Nat.le_of_dvd hp dvd
  have minimal (k : Nat) (lt : k<P) (e : ∀ t, stream f P (t+k) = stream f P t) : k=0 := by
    apply track.2.2.1 _ _ lt hp
    intro i _
    simpa [stream,Nat.add_comm] using e (a i)
  cases c with
  | false =>
    have z : ∀ t, stream f P (t+d) = stream f P t := by simpa using h
    by_cases l : d<P
    · have := minimal _ l z;omega
    · simp;omega
  | true =>
    have ne : d ≠ P := by
      intro eq
      have t := h 0
      rw [eq] at t
      simp [stream] at t
    have z : ∀ t, stream f P (t+2*d) = stream f P t := by
      intro t
      rw [show t+2*d=t+d+d by omega,h,h]
      simp
    have low : 2*d ≤ P := by
      obtain ⟨k,e⟩ := dvd
      have k2 : 2≤k := by
        by_cases a : k=0
        · simp [a] at e;omega
        by_cases b : k=1
        · simp [b] at e;omega
        omega
      rw [Nat.mul_comm,e]
      exact Nat.mul_le_mul_left d k2
    by_cases l : 2*d<P
    · have := minimal _ l z;omega
    · simp;omega

theorem normalized {n P : Nat} (np : 0<n) (g : Coset n P) : Grid n P := by
  obtain ⟨f,a,r,b,pi,t,rp,dvd,inside,inj,all,period,aligned⟩ := g
  obtain ⟨c,hc⟩ := constantXor period
  simp only [Nat.add_zero] at hc
  have size := shiftSize t (Nat.mul_pos rp np) dvd hc
  let F := fun k => stream f P (k+b)
  have read (x i) : F ((x+r*i)%P) = stream f P (x+(b+r*i)) := by
    simp only [F,stream,Nat.mod_add_mod,show x+r*i+b=x+(b+r*i) by omega]
  have same (i) (hi : i<n) (x y) :
      F ((x+r*i)%P) = F ((y+r*i)%P) ↔
        f ((x+a (pi i))%P) = f ((y+a (pi i))%P) := by
    obtain ⟨e,h⟩ := constantXor (aligned i hi)
    rw [read,read,h,h]
    simp [stream]
  refine ⟨r,c,F,rp,size,⟨t.1,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi rp) (Nat.le_of_dvd t.1 dvd)
  · intro x y hx hy h
    apply t.2.2.1 x y hx hy
    intro j hj
    obtain ⟨i,hi,rfl⟩ := all j hj
    exact (same i hi _ _).mp (h i hi)
  · intro x hx
    obtain ⟨j,hj,e,u⟩ := t.2.2.2 x hx
    obtain ⟨i,hi,rfl⟩ := all j hj
    refine ⟨i,hi,fun eq => e ((same i hi _ _).mp eq),?_⟩
    intro k hk ne
    exact inj k i hk hi (u _ (inside _ hk) (fun eq => ne ((same k hk _ _).mpr eq)))
  · intro x
    simpa only [F,stream,Nat.mod_add_mod,show x+r*n+b=x+b+r*n by omega] using hc (x+b)

theorem represents {n P : Nat} (g : Grid n P) : Coset n P := by
  obtain ⟨r,c,f,rp,size,t,h⟩ := g
  refine ⟨f,fun i => r*i,r,0,id,t,rp,⟨_,size.trans (Nat.mul_comm _ _)⟩,
    fun _ hi => hi,fun _ _ _ _ e => e,fun i hi => ⟨i,hi,rfl⟩,?_,?_⟩
  · intro x
    simp only [mark,stream,Nat.add_zero,h]
    cases c <;> simp
  · intros;simp

def CosetMaximum (n P : Nat) := Coset n P ∧ ∀ p, Coset n p → p ≤ P
theorem table :
    (CosetMaximum 15 32730 ∧ CosetMaximum 18 262044) ∧
    (Circular.Maximum 15 32760 ∧ Circular.Maximum 18 262080) :=
  ⟨⟨⟨represents small15,fun _ g => fifteen (normalized (by decide) g)⟩,
    ⟨represents small18,fun _ g => eighteen (normalized (by decide) g)⟩⟩,
   Circular.finiteOptima⟩
end Regular
#print axioms Regular.table

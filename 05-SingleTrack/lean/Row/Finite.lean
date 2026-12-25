import Row.Original
/-! Finite binary words, ordinary natural-number inverse BRGC ranks, and
Hamming distance. The hypotheses here are independent of stream comparison. -/
namespace DD
variable {x y : W} {n k : Nat}

def value (x : W) : Nat → Nat
  | 0 => 0
  | j+1 => 2 * value x j + (P x (j+1)).toNat

theorem EqP.value_eq (a : EqP x y k) : value x k = value y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [value,value,ih (a.sub (by omega)),a.par]

theorem First.rank_lt (f : First x y k) (l : k<n) : value x n < value y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [value,value]
    by_cases h : k=n
    · subst n; rw [f.eq.value_eq,f.even,f.odd]; simp
    have b := ih (by omega)
    cases P x (n+1) <;> cases P y (n+1) <;> simp <;> omega

theorem rank_lt (a : Per x n) (b : Per y n) (hn : 0<n) :
    value x n < value y n ↔ x ≺ y := by
  have aux : ∀ {u v : W}, Per u n → Per v n → u ≺ v → value u n < value v n := by
    rintro u v p q ⟨i,f⟩
    apply f.rank_lt
    apply Nat.lt_of_not_ge; intro l
    exact f.ne (congrFun ((f.eq.sub l).all p q hn) i)
  refine ⟨fun g => ?_,aux a b⟩
  apply Classical.byContradiction; intro d
  have e : y ≼ x := d
  by_cases h : y=x
  · rw [h] at g; omega
  exact Nat.not_lt_of_ge (Nat.le_of_lt (aux b a (e.strict h))) g

def dist (x y : W) : Nat → Nat
  | 0 => 0
  | j+1 => dist x y j + (if x j=y j then 0 else 1)

theorem Edge.one (a : Edge x y n) : dist x y n=1 := by
  obtain ⟨j,b,c,d⟩ := a
  have aux : ∀ m, m≤n → dist x y m=if j<m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [dist]
    | succ m ih =>
      intro u
      rw [dist,ih (by omega)]
      by_cases e : m=j
      · subst m; simp [c]
      rw [if_pos (d m u e)]
      split <;> split <;> omega
  rw [aux n (by omega),if_pos b]

abbrev Word (n : Nat) := Fin n → Bool
def takeBits (n : Nat) (x : W) : Word n := fun i => x i.val
def stream (hn : 0<n) (a : Word n) : W := fun i => a ⟨i%n,Nat.mod_lt _ hn⟩
def rot (hn : 0<n) (a : Word n) (i : Nat) : Word n :=
  fun j => a ⟨(i+j.val)%n,Nat.mod_lt _ hn⟩
def rank (hn : 0<n) (a : Word n) := value (stream hn a) n
def hamming (hn : 0<n) (a b : Word n) := dist (stream hn a) (stream hn b) n

variable {hn : 0<n} {a b : Word n}
theorem periodic (hn : 0<n) (a : Word n) : Per (stream hn a) n := by
  funext i; simp [R,stream,Nat.add_mod_left]
theorem stream_rot (hn : 0<n) (a : Word n) (i : Nat) :
    stream hn (rot hn a i) = R (stream hn a) i := by
  funext j; simp [stream,rot,R,Nat.add_mod_mod]
theorem readback (hn : 0<n) (a : Word n) : takeBits n (stream hn a)=a := by
  funext i; simp [takeBits,stream,Nat.mod_eq_of_lt i.isLt]
theorem periodic_take (hn : 0<n) (p : Per x n) : stream hn (takeBits n x)=x :=
  funext (fun i => p.bit i)

def Maximum (hn : 0<n) (a : Word n) :=
  ∀ i, i<n → rank hn (rot hn a i) ≤ rank hn a
def Minimum (hn : 0<n) (a : Word n) :=
  ∀ i, i<n → rank hn a ≤ rank hn (rot hn a i)
def OddPower (hn : 0<n) (a : Word n) :=
  ∃ p, 0<p ∧ p<n ∧ p ∣ n ∧ rot hn a p = a ∧
    (∀ i, 0<i → i<p → rot hn a i ≠ a) ∧ P (stream hn a) p=true
def Nonconstant (a : Word n) := ∃ i j, a i ≠ a j

theorem max_iff : Maximum hn a ↔ Big (stream hn a) := by
  unfold Maximum rank
  constructor
  · intro h i
    have d := h (i%n) (Nat.mod_lt _ hn)
    rw [stream_rot,(periodic hn a).red] at d
    exact fun c => Nat.not_lt_of_ge d ((rank_lt (periodic hn a) ((periodic hn a).rot i) hn).mpr c)
  · intro h i _
    rw [stream_rot]
    exact Nat.le_of_not_lt (fun c =>
      h i ((rank_lt (periodic hn a) ((periodic hn a).rot i) hn).mp c))

theorem min_iff : Minimum hn a ↔ Small (stream hn a) := by
  unfold Minimum rank
  constructor
  · intro h i
    have d := h (i%n) (Nat.mod_lt _ hn)
    rw [stream_rot,(periodic hn a).red] at d
    exact fun c => Nat.not_lt_of_ge d ((rank_lt ((periodic hn a).rot i) (periodic hn a) hn).mpr c)
  · intro h i _
    rw [stream_rot]
    exact Nat.le_of_not_lt (fun c =>
      h i ((rank_lt ((periodic hn a).rot i) (periodic hn a) hn).mp c))

theorem fixed_iff (i : Nat) : rot hn a i = a ↔ Per (stream hn a) i := by
  unfold Per
  rw [←stream_rot]
  exact ⟨fun e => by rw [e],fun e => by
    simpa only [readback] using congrArg (takeBits n) e⟩

theorem nonconstant_iff : Nonconstant a ↔ ¬Constant (stream hn a) := by
  constructor
  · rintro ⟨i,j,b⟩ h
    have q := (h i.val).trans (h j.val).symm
    exact b (by simpa [stream,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using q)
  · intro t
    apply Classical.byContradiction; intro e
    exact t (fun i => Classical.byContradiction (fun d =>
      e ⟨⟨i%n,Nat.mod_lt _ hn⟩,⟨0%n,Nat.mod_lt _ hn⟩,d⟩))

theorem oddPower_iff : ¬OddPower hn a ↔ Good (stream hn a) n := by
  constructor
  · intro t
    obtain ⟨p,r⟩ := (periodic hn a).root hn
    apply r.good
    have d := r.2.2 n hn (periodic hn a)
    by_cases l : p=n
    · exact Or.inl l
    exact Or.inr (Bool.eq_false_iff.mpr (fun o =>
      t ⟨p,r.1,by omega,r.dvd (periodic hn a),(fixed_iff _).mpr r.2.1,
        fun i b c v => Nat.not_le_of_lt c (r.2.2 i b ((fixed_iff _).mp v)),o⟩))
  · rintro g ⟨p,l,u,_,c,_,o⟩
    have e := g p l u ((fixed_iff _).mp c)
    rw [o] at e; contradiction

/-- Conjecture 3.12. The list is run in decreasing order of inverse BRGC rank. -/
theorem finite_degni_drisko (hn : 0<n) (a b : Word n)
    (A : Maximum hn a) (B : Maximum hn b)
    (lt : rank hn b < rank hn a)
    (gap : ∀ w : Word n, Maximum hn w → rank hn b < rank hn w → rank hn w < rank hn a → False)
    (eligible : ¬OddPower hn a) : hamming hn a b=1 := by
  apply Edge.one
  apply original _ (oddPower_iff.mp eligible)
  refine ⟨hn,periodic hn a,periodic hn b,max_iff.mp A,max_iff.mp B,
    (rank_lt (periodic hn b) (periodic hn a) hn).mp lt,?_⟩
  intro z p s l u
  apply gap (takeBits n z)
  · rwa [max_iff,periodic_take hn p]
  · unfold rank; rw [periodic_take hn p]; exact (rank_lt (periodic hn b) p hn).mpr l
  · unfold rank; rw [periodic_take hn p]; exact (rank_lt p (periodic hn a) hn).mpr u

theorem between_small (h : Small y) (b : ¬Constant y) (l : x ≺ z) (u : z ≺ y) :
    ¬Constant z := by
  intro t
  obtain ⟨i,w⟩ := nzAbove l
  have a := lead1 ((t i).symm.trans w) u.le
  exact b (fun j => by simpa [R,a] using lead1 a (h j))

/-- Consecutive entries restricted to the nonconstant forward minima still
differ in one coordinate at every prime length. -/
theorem prime_path (hn : 0<n) (hp : Prime n) (a b : Word n)
    (A : Minimum hn a) (B : Minimum hn b)
    (na : Nonconstant a) (nb : Nonconstant b)
    (lt : rank hn a < rank hn b)
    (gap : ∀ w : Word n, Minimum hn w → Nonconstant w →
      rank hn a < rank hn w → rank hn w < rank hn b → False) :
    hamming hn a b=1 := by
  apply Edge.one
  apply prime_forward _ hp ((nonconstant_iff (hn:=hn)).mp na)
  refine ⟨hn,periodic hn a,periodic hn b,min_iff.mp A,min_iff.mp B,
    (rank_lt (periodic hn a) (periodic hn b) hn).mp lt,?_⟩
  intro z p s l u
  apply gap (takeBits n z)
  · rwa [min_iff,periodic_take hn p]
  · rw [nonconstant_iff (hn:=hn),periodic_take hn p]
    exact between_small (min_iff.mp B) ((nonconstant_iff (hn:=hn)).mp nb) l u
  · unfold rank; rw [periodic_take hn p]; exact (rank_lt (periodic hn a) p hn).mpr l
  · unfold rank; rw [periodic_take hn p]; exact (rank_lt p (periodic hn b) hn).mpr u
end DD

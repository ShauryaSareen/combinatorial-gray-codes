import Std
/-!
An exact set of binary choices for all cyclic shifts. The exceptional case
n = 2^k + 1 replaces 2^k by 7 so that no two choices are opposite units.
There is no dependence on an analytic theorem in this file.
-/
namespace BandSwitch

def Picks : List Nat → Nat → Prop
  | [], t => t = 0
  | d::ds, t => Picks ds t ∨ ∃ u, Picks ds u ∧ t = d + u

theorem permPicks {l l' : List Nat} (p : l.Perm l') :
    ∀ t, Picks l t → Picks l' t := by
  induction p with
  | nil => exact fun _ h => h
  | cons a p ih =>
    intro t h
    simp only [Picks] at h ⊢
    rcases h with h|⟨u,g,e⟩
    · exact .inl (ih t h)
    exact .inr ⟨u,ih u g,e⟩
  | swap x y l =>
    intro t h
    simp only [Picks] at h ⊢
    rcases h with (h|⟨u,h,e⟩)|⟨u,h,e⟩
    · exact .inl (.inl h)
    · exact .inr ⟨u,.inl h,e⟩
    rcases h with h|⟨v,h,f⟩
    · exact .inl (.inr ⟨u,h,e⟩)
    exact .inr ⟨y+v,.inr ⟨v,h,rfl⟩,by omega⟩
  | trans _ _ ih jh => exact fun t h => jh t (ih t h)

def low : Nat → List Nat
  | 0 => []
  | k+1 => 2^k :: low k

theorem low_length (k : Nat) : (low k).length = k := by
  induction k <;> simp_all [low]

theorem low_mem {k d : Nat} (h : d ∈ low k) : ∃ j, j < k ∧ d = 2^j := by
  induction k with
  | zero => simp [low] at h
  | succ k ih =>
    rw [low,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨k,by omega,h⟩
    obtain ⟨j,b,e⟩ := ih h
    exact ⟨j,by omega,e⟩

theorem bound {k d : Nat} (h : d ∈ low k) : 2*d ≤ 2^k := by
  obtain ⟨j,b,rfl⟩ := low_mem h
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) b

theorem low_picks {k t : Nat} (h : t < 2^k) : Picks (low k) t := by
  induction k generalizing t with
  | zero => simp [low,Picks] at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [low,Picks]
    by_cases b : t<2^k
    · exact .inl (ih b)
    exact .inr ⟨t-2^k,ih (by omega),by omega⟩

theorem parity (j : Nat) : 2^j=1 ∨ (2^j)%2=0 := by
  cases j with
  | zero => exact .inl rfl
  | succ j => rw [Nat.pow_succ]; omega

theorem low_order (k : Nat) : (low k).Pairwise (· > ·) := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    rw [low,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro d h
    obtain ⟨j,b,rfl⟩ := low_mem h
    exact Nat.pow_lt_pow_right (by decide) b

theorem seven (k : Nat) : Nat.Coprime 7 (2^k+1) := by
  have h : (2^k)%7=1 ∨ (2^k)%7=2 ∨ (2^k)%7=4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ,←Nat.mod_mul_mod (2^k) 2 7]
      rcases ih with h|h|h <;> rw [h] <;> decide
  unfold Nat.Coprime
  rw [Nat.gcd_rec,←Nat.mod_add_mod (2^k) 7 1]
  rcases h with h|h|h <;> rw [h] <;> decide

def choices (n : Nat) :=
  let k := n.log2
  (if n=2^k+1 then 7 else 2^k) :: low k

def Distinct (n : Nat) (ds : List Nat) : Prop :=
  ds.Pairwise (fun a b => a≠b ∧ a+b≠n)

theorem optimalChoices {n : Nat} (large : 17 ≤ n) (odd : n%2=1) :
    (choices n).length = n.log2+1 ∧
    2^n.log2 < n ∧ n ≤ 2^(n.log2+1) ∧
    (∀ d ∈ choices n, 0 < d ∧ d < n ∧ Nat.Coprime d n) ∧
    Distinct n (choices n) ∧
    (∀ t, t<n → Picks (choices n) t) := by
  let k := n.log2
  have kl : 4 ≤ k := (Nat.le_log2 (by omega : n≠0)).mpr (by change 16 ≤ n; omega)
  have kk : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 2>0) kl
  have lo : 2^k < n := by
    have : 2^k ≤ n := Nat.log2_self_le (by omega)
    have := parity k
    omega
  have hi : n < 2^(k+1) := Nat.lt_log2_self
  have unit : Nat.Coprime 2 n := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec,odd]; decide
  let a := if n=2^k+1 then 7 else 2^k
  change (a :: low k).length = k+1 ∧ 2^k<n ∧ n≤2^(k+1) ∧
    (∀ d ∈ a :: low k, 0 < d ∧ d < n ∧ Nat.Coprime d n) ∧
    Distinct n (a :: low k) ∧ (∀ t, t<n → Picks (a :: low k) t)
  refine ⟨by simp [low_length],lo,by omega,?_,?_,?_⟩
  · intro d h
    rcases List.mem_cons.mp h with rfl|h
    · unfold a
      split
      · rename_i e
        exact ⟨by omega,by omega,e.symm ▸ seven k⟩
      exact ⟨by omega,lo,unit.pow_left _⟩
    have q := bound h
    obtain ⟨j,b,rfl⟩ := low_mem h
    exact ⟨Nat.pow_pos (by decide),by omega,unit.pow_left _⟩
  · unfold Distinct
    rw [List.pairwise_cons]
    constructor
    · intro d h
      have q := bound h
      obtain ⟨j,b,rfl⟩ := low_mem h
      have := parity j
      have := parity k
      unfold a; split <;> omega
    clear a
    have aux : ∀ l : List Nat, l.Pairwise (· > ·) → (∀ d ∈ l, 2*d ≤ 2^k) →
        l.Pairwise (fun a b => a≠b ∧ a+b≠n) := by
      intro l o m
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.pairwise_cons] at o ⊢
        refine ⟨?_,ih o.2 (fun d h => m d (.tail _ h))⟩
        intro b h
        have := m a (.head _)
        have := o.1 b h
        omega
    exact aux _ (low_order k) (fun _ h => bound h)
  intro t ht
  rw [Picks]
  by_cases b : t<2^k
  · exact .inl (low_picks b)
  rw [Nat.pow_succ] at hi
  right
  refine ⟨t-a,low_picks ?_,?_⟩ <;> unfold a <;> split <;> omega

end BandSwitch

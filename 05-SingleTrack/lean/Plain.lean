import Main
/-! Independent restatement of the Paper 05 optimum, written from the paper's Section 1.
The statement `plain_optimum` uses no project definition except those in this file. -/
namespace Plain
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- X_t(i) = f(t - a_i). The track f is a P-periodic function on Int, the heads are arbitrary. -/
structure SingleTrack (n P : Nat) (f : Int → Bool) (a : Nat → Int) : Prop where
  pos : 0 < P
  periodic : ∀ t, f (t + P) = f t
  /-- the P words are distinct -/
  distinct : ∀ s t : Nat, s < P → t < P → (∀ i, i < n → f (s - a i) = f (t - a i)) → s = t
  /-- exactly one coordinate changes from word t to word t+1; t = P-1 is the closing step -/
  oneflip : ∀ t : Nat, t < P → ∃ i, i < n ∧ f (t + 1 - a i) ≠ f (t - a i) ∧
    ∀ j, j < n → j ≠ i → f (t + 1 - a j) = f (t - a j)

def Attains (n P : Nat) : Prop := ∃ f a, SingleTrack n P f a

theorem mul_per {f : Int → Bool} {P : Nat} (h : ∀ t, f (t + P) = f t) (k : Nat) (t : Int) :
    f (t + P * k) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [show t + (P:Int) * ((k+1 : Nat) : Int) = (t + P*k) + P by grind, h, ih]

theorem emod_per {f : Int → Bool} {P : Nat} (pos : 0 < P) (h : ∀ t, f (t + P) = f t) (t : Int) :
    f (t % P) = f t := by
  have e := Int.emod_add_mul_ediv t P
  rcases Int.le_total 0 (t / P) with q | q
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le q
    rw [← mul_per h k (t % P), ← hk, e]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(t / P) by omega)
    rw [← mul_per h k t, ← hk]
    congr 1
    grind

theorem to_code {n P : Nat} (h : Attains n P) : Nonempty (Tracks.Code n P) := by
  obtain ⟨f, a, pos, per, dis, one⟩ := h
  have P0 : (0:Int) < P := by omega
  let b : Nat → Nat := fun i => ((-a i) % P).toNat
  have hb (i) : ((b i : Nat) : Int) = (-a i) % P := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  -- value of the code at time t depends on t mod P
  have val (t i : Nat) : f (((t + b i : Nat) : Int)) = f (((t % P : Nat) : Int) - a i) := by
    rw [← emod_per pos per, ← emod_per pos per (((t % P : Nat) : Int) - a i)]
    congr 1
    rw [Int.natCast_add, hb, Int.natCast_emod, Int.add_emod_emod, Int.sub_eq_add_neg, Int.emod_add_emod]
  have vs (t i : Nat) : f (((t + 1 + b i : Nat) : Int)) = f (((t % P : Nat) : Int) + 1 - a i) := by
    rw [← emod_per pos per, ← emod_per pos per (((t % P : Nat) : Int) + 1 - a i)]
    congr 1
    rw [Int.natCast_add, hb, Int.natCast_add, Int.natCast_emod, Int.add_emod_emod,
      show ((t:Int) % P + 1 - a i) = (t:Int) % P + (1 - a i) by omega, Int.emod_add_emod]
    congr 1; simp; omega
  refine ⟨⟨pos, fun t => f t, b, fun t => by simpa using per t, ?_, ?_⟩⟩
  · intro t
    obtain ⟨i, hi, ne, eq⟩ := one (t % P) (Nat.mod_lt _ pos)
    refine ⟨i, hi, ?_, ?_⟩
    · simp only [Tracks.change]
      rw [val, vs]; revert ne; cases f _ <;> cases f _ <;> simp
    intro j hj c
    apply Classical.byContradiction; intro ne'
    simp only [Tracks.change] at c
    rw [val, vs, eq j hj (fun e => ne' e.symm)] at c
    simp at c
  intro t u e
  apply dis _ _ (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  intro i hi
  have := e i hi
  simp only [val] at this
  exact this

theorem of_code {n P : Nat} (C : Tracks.Code n P) : Attains n P := by
  have pos := C.pos
  have P0 : (0:Int) < P := by omega
  let g : Int → Bool := fun x => C.f (x % P).toNat
  have fm (k t : Nat) : C.f (t + P * k) = C.f t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, C.per, ih]
  have gn (t : Nat) : g t = C.f t := by
    simp only [g]
    rw [← Int.natCast_emod, Int.toNat_natCast]
    have := fm (t / P) (t % P)
    rwa [Nat.mod_add_div, eq_comm] at this
  refine ⟨g, fun i => -(C.a i : Int), pos, fun t => by simp [g], ?_, ?_⟩
  · intro s t hs ht e
    have := C.sep s t (fun i hi => by
      have := e i hi
      rw [show (s:Int) - -(C.a i : Int) = ((s + C.a i : Nat) : Int) by omega,
        show (t:Int) - -(C.a i : Int) = ((t + C.a i : Nat) : Int) by omega, gn, gn] at this
      exact this)
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at this
  intro t _
  obtain ⟨i, hi, c, u⟩ := C.one t
  have k0 (j : Nat) : g ((t:Int) - -(C.a j : Int)) = C.f (t + C.a j) := by
    rw [show (t:Int) - -(C.a j : Int) = ((t + C.a j : Nat) : Int) by omega, gn]
  have k1 (j : Nat) : g ((t:Int) + 1 - -(C.a j : Int)) = C.f (t + 1 + C.a j) := by
    rw [show (t:Int) + 1 - -(C.a j : Int) = ((t + 1 + C.a j : Nat) : Int) by omega, gn]
  refine ⟨i, hi, ?_, ?_⟩
  · rw [k0, k1]; simp only [Tracks.change] at c
    revert c; cases C.f (t + C.a i) <;> cases C.f (t + 1 + C.a i) <;> simp
  intro j hj ne
  rw [k0, k1]
  apply Classical.byContradiction; intro d
  exact ne (u j hj (by
    simp only [Tracks.change]
    revert d; cases C.f (t + C.a j) <;> cases C.f (t + 1 + C.a j) <;> simp)).symm

/-- For every odd prime p and every exponent e ≥ 2 the largest period of a binary single-track
Gray code of length p^e, over all tracks and all head positions, is 2^(p^e) - 2^(p^(e-1)). -/
theorem plain_optimum (p e : Nat) (hp : IsPrime p) (odd : p ≠ 2) (he : 2 ≤ e) :
    Attains (p^e) (2^(p^e) - 2^(p^(e-1))) ∧
    ∀ P, Attains (p^e) P → P ≤ 2^(p^e) - 2^(p^(e-1)) := by
  have po : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
    exact h
  have m := PrimeTracks.optimum (p:=p) (k:=e-1) ⟨by have := hp.1; omega, hp.2⟩ po (by omega)
  rw [← Nat.pow_succ, show (e-1).succ = e by omega] at m
  exact ⟨m.1.elim of_code, fun P h => (to_code h).elim (m.2 P)⟩
end Plain
#print axioms Plain.plain_optimum

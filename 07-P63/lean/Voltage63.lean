import Balance63
namespace P63.Q
open Star
variable {m d : Nat}

/-- partial sums -/
def sum (s : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => sum s n + s n
theorem sum_add (s : Nat → Int) (hs : ∀ n, s (n+d) = s n) (n : Nat) :
    sum s (n+d) = sum s n + sum s d := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [Nat.succ_add]; simp only [sum, hs, ih]; omega
theorem per_mul {α : Type} (f : Nat → α) (h : ∀ n, f (n+d) = f n) (n j : Nat) : f (n + j*d) = f n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]
theorem per_mod {α : Type} (f : Nat → α) (h : ∀ n, f (n+d) = f n) (n : Nat) : f (n % d) = f n := by
  have := per_mul f h (n % d) (n / d)
  rw [← this, Nat.mul_comm, Nat.mod_add_div]
theorem sum_mul (s : Nat → Int) (hs : ∀ n, s (n+d) = s n) (n j : Nat) :
    sum s (n+j*d) = sum s n + j * sum s d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, sum_add s hs, ih, Int.natCast_succ, Int.add_mul]; omega

/-- General voltage lift: `q` lists one representative of every orbit, consecutive ones are
adjacent after the shift `s n`, and the total shift is invertible modulo m. -/
theorem voltLift (t : Board m) (hm : 3 ≤ m)
    (fix : ∃ M N, M ≠ N ∧ t.atPos M = M ∧ t.atPos N = N) (ord : pow t m = one m)
    (hd : 0 < d) (q : Nat → Board m) (c : Nat → Fin m) (s : Nat → Int)
    (qper : ∀ n, q (n+d) = q n) (sper : ∀ n, s (n+d) = s n)
    (cover : ∀ v, ∃ i, i < d ∧ ∃ z, izt (twist t) m z (q i) = v)
    (diff : ∀ i j z, i < d → j < d → izt (twist t) m z (q i) = q j → i = j)
    (edge : ∀ n, Edge (q n) (izt (twist t) m (s n) (q (n+1))) (c n))
    (r : Nat) (hr : ((r : Int) * sum s d) % m = 1 % m) :
    ∃ v : Fin (m*d) → Board m, IsBalanced v ∧ ShiftInvariant v (twist t) := by
  have hord := twist_order t ord
  have m0 : 0 < m := by omega
  let W : Nat → Board m := fun n => izt (twist t) m (sum s n) (q n)
  have add := fun a b x => izt_add (F := twist t) m0 hord a b x
  have wAdd (n j : Nat) : W (n + j*d) = izt (twist t) m (j * sum s d) (W n) := by
    simp only [W]
    rw [add, sum_mul s sper, per_mul q qper, Int.add_comm]
  have wEdge (n : Nat) : Adj (W n) (W (n+1)) := by
    refine ⟨iter succ (sum s n % m).toNat (c n), ?_⟩
    simp only [W, sum]
    rw [← add]
    exact iter_edge t _ _ _ _ (edge n)
  have zero (x : Board m) (z : Int) (h : z % m = 0) : izt (twist t) m z x = x := by
    unfold izt; rw [h]; rfl
  have wPer (n : Nat) : W (n + m*d) = W n := by
    rw [wAdd, zero]; exact Int.mul_emod_right _ _
  have wMod := fun n => per_mod W wPer n
  have hL : 3 ≤ m*d := Nat.le_trans hm (Nat.le_mul_of_pos_right m hd)
  -- the sheet number is determined
  have unr (j : Nat) (h : ((j:Int) * sum s d) % m = 0) : j % m = 0 := by
    have a : ((r:Int) * (j * sum s d)) % m = 0 := by rw [Int.mul_emod, h]; simp
    have b : ((r:Int) * (j * sum s d)) = j * (r * sum s d) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (r:Int)]
    rw [b, Int.mul_emod, hr, ← Int.mul_emod, Int.mul_one] at a
    omega
  have wInj0 (n j : Nat) (h : W (n + j*d) = W n) : j % m = 0 := by
    rw [wAdd] at h
    unfold izt at h
    have f := twist_free t fix _ _ h
    apply unr
    have p := Int.emod_nonneg ((j:Int) * sum s d) (show (m:Int) ≠ 0 by omega)
    have l := Int.emod_lt_of_pos ((j:Int) * sum s d) (show (0:Int) < m by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at f
    omega
  have wInjLe (a b : Nat) (hab : a ≤ b) (hb : b < m*d) (h : W a = W b) : a = b := by
    have e : a % d = b % d := by
      apply diff _ _ (- sum s b + sum s a) (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
      rw [per_mod q qper, per_mod q qper, ← add]
      change izt (twist t) m (-sum s b) (W a) = q b
      rw [h]; simp only [W]; rw [add]; exact zero _ _ (by rw [Int.add_left_neg]; simp)
    have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod b d
    have h3 : a / d ≤ b / d := Nat.div_le_div_right hab
    have h4 : b = a + (b/d - a/d)*d := by
      rw [Nat.sub_mul, Nat.mul_comm (b/d), Nat.mul_comm (a/d)]
      have := Nat.mul_le_mul_left d h3
      omega
    have h5 := wInj0 a (b/d - a/d) (by rw [← h4, h])
    have h6 : b / d < m := (Nat.div_lt_iff_lt_mul hd).2 hb
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h6)] at h5
    rw [h5, Nat.zero_mul] at h4; exact h4.symm
  have wCover (v : Board m) : ∃ n, n < m*d ∧ W n = v := by
    obtain ⟨i, hi, z, hz⟩ := cover v
    let j : Nat := ((r:Int) * (z - sum s i) % m).toNat
    have hj0 := Int.emod_nonneg ((r:Int) * (z - sum s i)) (show (m:Int) ≠ 0 by omega)
    have hj1 := Int.emod_lt_of_pos ((r:Int) * (z - sum s i)) (show (0:Int) < m by omega)
    have hj : (j:Int) = (r:Int) * (z - sum s i) % m := Int.toNat_of_nonneg hj0
    refine ⟨i + j*d, ?_, ?_⟩
    · have : (j+1)*d ≤ m*d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.succ_mul] at this; omega
    · rw [wAdd]; simp only [W]; rw [add, ← hz]
      apply izt_congr
      have e1 : ((j:Int) * sum s d) % m = (z - sum s i) % m := by
        rw [hj, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have : (r:Int) * (z - sum s i) * sum s d = (r * sum s d) * (z - sum s i) := by
          rw [Int.mul_assoc, Int.mul_comm (z - sum s i), ← Int.mul_assoc]
        rw [this, Int.mul_emod, hr, ← Int.mul_emod, Int.one_mul]
      rw [Int.add_emod, e1, ← Int.add_emod]; congr 1; omega
  have wShift (n : Nat) : twist t (W n) = W (n + r*d) := by
    rw [wAdd, izt_congr hr]
    unfold izt
    rw [show ((1:Int) % m) = 1 from Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  let v : Fin (m*d) → Board m := fun i => W i.val
  have vH : IsHamCycle v := by
    refine ⟨hL, ?_, ?_, ?_⟩
    · intro i j h
      apply Fin.ext
      rcases Nat.le_total i.val j.val with e | e
      · exact wInjLe _ _ e j.isLt h
      · exact (wInjLe _ _ e i.isLt h.symm).symm
    · intro x
      obtain ⟨n, hn, e⟩ := wCover x
      exact ⟨⟨n, hn⟩, e⟩
    · intro i
      change Adj (W i.val) (W ((i.val+1) % (m*d)))
      rw [wMod]; exact wEdge _
  have vS : ShiftInvariant v (twist t) := by
    refine ⟨r*d, fun i => ?_⟩
    change twist t (W i.val) = W ((i.val + r*d) % (m*d))
    rw [wMod]; exact wShift _
  exact ⟨v, shift_balanced t v vH vS, vS⟩
#print axioms voltLift
end P63.Q

import Corollaries
namespace Gray06E
open Gray06D

theorem half_and (x y : Nat) :
    (x &&& y) / 2 = ((x / 2) &&& (y / 2)) := by
  have eq : ∀ z : Nat, z / 2 = z >>> 1 := by
    intro z
    rw [Nat.shiftRight_eq_div_pow]
  rw [eq,eq,eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

theorem single_bit {d : Nat} (p : d ≠ 0) (q : (d &&& (d-1)) = 0) :
    ∃ k : Nat, d = 2^k := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have h := half_and d (d-1)
    rw [q] at h
    by_cases e : d%2 = 0
    · rw [show (d-1)/2=d/2-1 by omega] at h
      obtain ⟨k,hk⟩ := ih (d/2) (by omega) (by omega) h.symm
      exact ⟨k+1,by rw [Nat.pow_succ,← hk];omega⟩
    · rw [show (d-1)/2=d/2 by omega,Nat.and_self] at h
      exact ⟨0,by rw [Nat.pow_zero];omega⟩

theorem flip_iff {x y} : oneFlip x y = true ↔ ∃ k : Nat, (x ^^^ y) = 2^k := by
  simp only [oneFlip,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨p,q⟩
    exact single_bit p q
  · rintro ⟨k,hk⟩
    rw [hk,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
    exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide)),rfl⟩

/-- Destination of bit j, under a shift i of the low n positions. -/
def dst (n i j : Nat) := if j < n then (j+i)%n else j

theorem dst_zero (n j : Nat) : dst n 0 j = j := by
  unfold dst
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rfl

theorem dst_comp (n i k j : Nat) : dst n i (dst n k j) = dst n (i+k) j := by
  by_cases h : j < n
  · have p : 0 < n := by omega
    simp only [dst,if_pos h,if_pos (Nat.mod_lt (j+k) p),Nat.mod_add_mod]
    rw [show j+k+i=j+(i+k) by omega]
  · simp [dst,h]

theorem dst_reduce (n i j : Nat) : dst n (i%n) j = dst n i j := by
  simp only [dst,Nat.add_mod_mod]

theorem dst_inverse {n : Nat} (p : 0 < n) (i j) :
    dst n i (dst n (n-i%n) j) = j := by
  rw [← dst_reduce n i,dst_comp,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i p)),
      ← dst_reduce n n,Nat.mod_self,dst_zero]

theorem dst_inj {n : Nat} (p : 0 < n) (i x y) (e : dst n i x = dst n i y) : x = y := by
  have h (z) : dst n (n-i%n) (dst n i z) = z := by
    rw [dst_comp,Nat.add_comm,← dst_comp,dst_inverse p]
  rw [← h x,← h y,e]

theorem at_dst {n : Nat} (p : 0 < n) {x y i : Nat}
    (h : ∀ j, x.testBit (dst n i j) = y.testBit (dst n i j)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e := h (dst n (n-i%n) j)
  rw [dst_inverse p] at e
  exact e

def rot (n i x : Nat) :=
  turn n (i%n) (x % (2^n)) ||| ((x >>> n) <<< n)

theorem rot_bit {n : Nat} (p : 0 < n) (i x j : Nat) :
    (rot n i x).testBit (dst n i j) = x.testBit j := by
  by_cases h : j < n
  · have hi := Nat.mod_lt i p
    have b := Nat.mod_lt x (Nat.pow_pos (a:=2) (n:=n) (by decide))
    have h' : dst n i j < n := by rw [dst,if_pos h];exact Nat.mod_lt _ p
    rw [rot,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [show ¬dst n i j ≥ n by omega,decide_false,Bool.false_and,Bool.or_false]
    rw [turn_bit b h' hi]
    have d : dst n i j = (j+i%n)%n := by rw [dst,if_pos h,Nat.add_mod_mod]
    by_cases w : j+i%n < n
    · rw [Nat.mod_eq_of_lt w] at d
      rw [if_pos (by omega),show dst n i j - i%n = j by omega]
      simp [Nat.testBit_mod_two_pow,h]
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt w),Nat.mod_eq_of_lt (by omega)] at d
      rw [if_neg (by omega),show n-i%n+dst n i j = j by omega]
      simp [Nat.testBit_mod_two_pow,h]
  · have b : turn n (i%n) (x % (2^n)) < 2^n := by
      unfold turn rol
      rw [Nat.one_shiftLeft]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right
      (by decide) (show n ≤ j by omega)))
    rw [rot,Nat.testBit_or,dst,if_neg h,e,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.add_sub_of_le (show n ≤ j by omega)]
    simp [show j ≥ n by omega]

theorem rot_oneFlip {n : Nat} (p : 0 < n) (i x y : Nat) (h : oneFlip x y = true) :
    oneFlip (rot n i x) (rot n i y) = true := by
  obtain ⟨k,hk⟩ := flip_iff.mp h
  apply flip_iff.mpr
  refine ⟨dst n i k, at_dst p (i:=i) ?_⟩
  intro j
  rw [Nat.testBit_xor,rot_bit p,rot_bit p,← Nat.testBit_xor,hk,
    Nat.testBit_two_pow,Nat.testBit_two_pow]
  have he : dst n i k = dst n i j ↔ k = j :=
    ⟨dst_inj p i _ _,congrArg (dst n i)⟩
  simp [he]

theorem rot_bounded {n x : Nat} (h : x < 1 <<< n) (i) :
    rot n i x = turn n (i%n) x := by
  rw [Nat.one_shiftLeft] at h
  rw [rot,Nat.mod_eq_of_lt h,Nat.shiftRight_eq_zero _ _ h]
  simp

theorem cyclic_ring {n : Nat} (hn : 1 < n) : Cyclic (ring n) (rot n) := by
  have p : 0 < n := by omega
  constructor
  · exact hn
  · intro x
    apply Nat.eq_of_testBit_eq
    intro j
    simpa only [dst_zero] using rot_bit p 0 x j
  · intro i k x
    apply at_dst p (i:=i+k)
    intro j
    rw [rot_bit p,← dst_comp,rot_bit p,rot_bit p]
  · intro i x
    change rot n i x = rot n (i%n) x
    simp only [rot,Nat.mod_mod]
  · intro i x hx
    rw [rot_bounded (n:=n) hx]
    unfold turn rol
    exact Nat.mod_lt _ (by change 0 < 1 <<< n; rw [Nat.one_shiftLeft]; exact Nat.pow_pos (by decide))
  · intro i x hi hx
    rw [rot_bounded (n:=n) hx,Nat.mod_eq_of_lt (show i<n from hi)]
    rfl
  · exact rot_oneFlip p

theorem necklaceToTrack {n : Nat} (hn : 1 < n) {P : List Nat}
    (p : P.Perm (representatives (ring n) (free (ring n))))
    (h : P ≠ []) (l : Lift (ring n) P 1) :
    ∃ R, RawCycle (FreeWord (ring n)) R ∧ SingleTrack n R ∧ R.length = n * P.length :=
  toSingleTrack (cyclic_ring hn) p h l
end Gray06E

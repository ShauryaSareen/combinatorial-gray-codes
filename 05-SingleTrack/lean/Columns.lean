import Raw
namespace Gray06D

def column (R : List Nat) (j : Nat) := R.map fun x => x.testBit j
def SingleTrack (n : Nat) (R : List Nat) : Prop :=
  ∀ j < n, ∃ X Y : List Bool, column R 0 = X ++ Y ∧ column R j = Y ++ X
def turn (n i x : Nat) := rol n x i

theorem turn_bit {n i j x : Nat} (hx : x < 2^n) (hj : j < n) (hi : i < n) :
    (turn n i x).testBit j = if i ≤ j then x.testBit (j-i) else x.testBit (n-i+j) := by
  unfold turn rol
  rw [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : i ≤ j
  · have e : x.testBit (n-i+j) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj,h,e]
  · simp [hj,h]

theorem turn_early {n i j x : Nat} (hx : x < 2^n) (hj : j < n) (hi : i < j) :
    (turn n i x).testBit j = (turn n (n-j+i) x).testBit 0 := by
  rw [turn_bit hx hj (by omega),turn_bit hx (by omega) (by omega),
    if_pos (by omega),if_neg (by omega)]
  congr 1
  omega

theorem turn_late {n i j x : Nat} (hx : x < 2^n) (hj : j < n) (hi : i < n-j) :
    (turn n (j+i) x).testBit j = (turn n i x).testBit 0 := by
  rw [turn_bit hx hj (by omega),turn_bit hx (by omega) (by omega)]
  by_cases h : i = 0
  · simp [h]
  · rw [if_neg (by omega),if_neg (by omega)]
    congr 1
    omega

def colPart (n : Nat) (B : List Nat) (j a q : Nat) :=
  (List.range q).flatMap fun i => B.map (fun x => (turn n (a+i) x).testBit j)

theorem col_split {a q n : Nat} (eq : a+q=n) (B : List Nat) (j : Nat) :
    column (develop (turn n) B n) j = colPart n B j 0 a ++ colPart n B j a q := by
  simp only [column,develop,List.map_flatMap,List.map_map,Function.comp_def]
  rw [← eq,List.range_add,List.flatMap_append,List.flatMap_map]
  simp [colPart]

theorem column_shift {n : Nat} {B : List Nat} (bound : ∀ x ∈ B, x < 2^n) :
    SingleTrack n (develop (turn n) B n) := by
  intro j hj
  refine ⟨colPart n B 0 0 (n-j),colPart n B 0 (n-j) j,col_split (by omega) B 0,?_⟩
  rw [col_split (a:=j) (q:=n-j) (by omega)]
  congr 1
  · unfold colPart
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro x hx
    simp only [Nat.zero_add]
    exact turn_early (bound x hx) hj (List.mem_range.mp hi)
  · unfold colPart
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro x hx
    simp only [Nat.zero_add]
    exact turn_late (bound x hx) hj (List.mem_range.mp hi)

/-- The developed nonconstant prime examples and the full-period
length-nine example are genuine single-track raw cycles. -/
theorem code5 : RawCycle (FreeWord (ring 5)) (fromOffsetOne (ring 5) q5 q5W) ∧
    SingleTrack 5 (fromOffsetOne (ring 5) q5 q5W) := by
  refine ⟨raw5,column_shift (B:=aligned (ring 5) q5 (q5W[1]?.getD [])) ?_⟩
  have h : ((aligned (ring 5) q5 (q5W[1]?.getD [])).all fun x => decide (x < 2^5)) = true :=
    by decide +kernel
  simpa [List.all_eq_true] using h

theorem code7 : RawCycle (FreeWord (ring 7)) (fromOffsetOne (ring 7) q7 q7W) ∧
    SingleTrack 7 (fromOffsetOne (ring 7) q7 q7W) := by
  refine ⟨raw7,column_shift (B:=aligned (ring 7) q7 (q7W[1]?.getD [])) ?_⟩
  have h : ((aligned (ring 7) q7 (q7W[1]?.getD [])).all fun x => decide (x < 2^7)) = true :=
    by decide +kernel
  simpa [List.all_eq_true] using h

theorem code9 : RawCycle (FreeWord (ring 9)) (fromOffsetOne (ring 9) q9 q9W) ∧
    SingleTrack 9 (fromOffsetOne (ring 9) q9 q9W) := by
  refine ⟨raw9,column_shift (B:=aligned (ring 9) q9 (q9W[1]?.getD [])) ?_⟩
  have h : ((aligned (ring 9) q9 (q9W[1]?.getD [])).all fun x => decide (x < 2^9)) = true :=
    by decide +kernel
  simpa [List.all_eq_true] using h

end Gray06D

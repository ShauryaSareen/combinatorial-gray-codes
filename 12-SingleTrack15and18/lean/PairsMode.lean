import Pair
/-! 
At most one change lies in three positions spaced 87372 apart.
Thus the sum of three values of either B or E is between -1 and 1.
A difference of two translates which is constant along the triple
has to vanish.  A quarter-period invariant E must then be zero.
-/
namespace PairsMode
set_option maxHeartbeats 1400000
open Net
variable {a : Nat → Nat} {b : Nat → Bool}

def B (b : Nat → Bool) (t : Nat) : Int := (b t).toNat
def E (b : Nat → Bool) (t : Nat) : Int := B b t - B b (t+324)

theorem vanish {g : Nat → Int} {p : Nat}
    (bd : ∀ t, -1 ≤ g t + g (t+87372) + g (t+174744) ∧
               g t + g (t+87372) + g (t+174744) ≤ 1)
    (hThree : ∀ t, g (t+87372) - g (t+87372+p) = g t - g (t+p))
    (t : Nat) : g t = g (t+p) := by
  have a := bd t
  have b := bd (t+p)
  have c := hThree t
  have d := hThree (t+87372)
  rw [show t+87372+87372=t+174744 by omega] at d
  rw [Nat.add_right_comm t p 87372,Nat.add_right_comm t p 174744] at b
  omega

variable (per : ∀ t, b (t+262116)=b t)
    (til809 : ∀ t, sum (fun i => (b (t+809*a i)).toNat) 18 = 1)
    (cnt : ∀ t, sum (fun k => (b (t+7281*k)).toNat) 36 = 2)

include per til809 cnt

theorem sparse {u v : Nat} (hu : b u=true) (hv : b v=true)
    (e : u%29124=v%29124) : u%262116=v%262116 := by
  obtain ⟨w,_,_,_,nw,h⟩ := Pair.other per til809 cnt hv
  rcases h u hu (by omega) with r|r
  · exact r
  · omega

theorem bound (t : Nat) :
    0 ≤ B b t + B b (t+87372) + B b (t+174744) ∧
    B b t + B b (t+87372) + B b (t+174744) ≤ 1 := by
  have d (x : Nat) (k : Nat) (k' : k=87372 ∨ k=174744)
      (h : b x=true) (h' : b (x+k)=true) : False := by
    have z := sparse per til809 cnt h h' (by omega)
    omega
  have i := d t 87372 (.inl rfl)
  have j := d t 174744 (.inr rfl)
  have k := d (t+87372) 87372 (.inl rfl)
  rw [show t+87372+87372=t+174744 by omega] at k
  unfold B
  cases p : b t <;> cases q : b (t+87372) <;> cases r : b (t+174744) <;>
    simp_all [Bool.toNat]

theorem raw
    (hThree : ∀ t, B b (t+87372) - B b (t+87372+131058) = B b t - B b (t+131058))
    (t : Nat) : B b t = B b (t+131058) :=
  vanish (g:=B b) (fun u => by have := bound per til809 cnt u; omega) hThree t

theorem moved {p : Nat}
    (hThree : ∀ t, E b (t+87372) - E b (t+87372+p) = E b t - E b (t+p))
    (t : Nat) : E b t = E b (t+p) := by
  refine vanish (g:=E b) ?_ hThree t
  intro u
  have x := bound per til809 cnt u
  have y := bound per til809 cnt (u+324)
  rw [Nat.add_right_comm u 324 87372,Nat.add_right_comm u 324 174744] at y
  unfold E
  omega

theorem diff
    (hThree : ∀ t, E b (t+87372) - E b (t+87372+131058) = E b t - E b (t+131058))
    (t : Nat) : E b t = E b (t+131058) :=
  moved per til809 cnt hThree t

theorem triple (t : Nat) (x : b t=true) (y : b (t+65529)=true)
    (z : b (t+131058)=true) : False := by
  obtain ⟨w,_,_,_,_,h⟩ := Pair.other per til809 cnt x
  have u := h _ y (by omega)
  have v := h _ z (by omega)
  omega

theorem quarter
    (hHalf : ∀ t, E b t = E b (t+131058))
    (hThree : ∀ t, E b (t+87372) - E b (t+87372+65529) = E b t - E b (t+65529))
    (t : Nat) : E b t = 0 := by
  have y := moved per til809 cnt hThree t
  have z := hHalf t
  have hp (u : Nat) (h : 0<E b u) : b u=true := by
    cases e : b u <;> simp [E,B,e] at h ⊢ <;> omega
  have hn (u : Nat) (h : E b u<0) : b (u+324)=true := by
    cases e : b (u+324) <;> simp [E,B,e] at h ⊢ <;> omega
  rcases Int.lt_trichotomy (E b t) 0 with w|w|w
  · have i := hn t w
    have j := hn (t+65529) (by omega)
    have k := hn (t+131058) (by omega)
    rw [Nat.add_right_comm] at j k
    exact (triple per til809 cnt _ i j k).elim
  · exact w
  · exact (triple per til809 cnt _ (hp t w) (hp (t+65529) (by omega))
       (hp (t+131058) (by omega))).elim

end PairsMode
#check @PairsMode.raw
#check @PairsMode.diff
#check @PairsMode.quarter
#print axioms PairsMode.raw
#print axioms PairsMode.diff
#print axioms PairsMode.quarter

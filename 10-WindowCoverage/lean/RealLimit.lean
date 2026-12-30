import Theorem9
/- Dedekind cuts on the nonnegative rationals. Nonnegative fractions suffice:
all limits constructed here are strictly positive and finite. -/
namespace Line.Gap
abbrev Cut := Fraction → Prop
def pos (x : Fraction) := 0 < x.denom
def LT (x y : Fraction) := x.num*y.denom < y.num*x.denom

structure RealCut (C : Cut) : Prop where
  genuine : ∀ x, C x → pos x
  inhabited : ∃ x, C x
  proper : ∃ x, pos x ∧ ¬C x
  down : ∀ x y, pos x → LE x y → C y → C x
  rounded : ∀ x, C x → ∃ y, C y ∧ LT x y

def lowerAt (x : Fraction) (C : Cut) := ∀ p, pos p → LT p x → C p
def upperAt (C : Cut) (y : Fraction) := ∀ p, C p → LT p y

def near (C : Cut) (x : Fraction) (a n : Nat) :=
  (∀ p, C p → Below p x a n) ∧ (∀ p, pos p → ¬C p → Below x p a n)

def alpha (q h : Nat) : Cut :=
  fun p => pos p ∧ (LT p (alphaLow q h) ∨ ∃ r, LT p (L q h r))

variable {x y z : Fraction} {q h k r : Nat}

theorem le_lt (a : LE x y) (b : LT y z) (px : pos x) (py : pos y) : LT x z := by
  unfold LE at a
  unfold LT at *
  unfold pos at *
  have u := Nat.mul_le_mul_right z.denom a
  have v := Nat.mul_lt_mul_of_pos_right b px
  apply Nat.lt_of_mul_lt_mul_right (a:=y.denom)
  grind

theorem lt_le (a : LT x y) (b : LE y z) (py : pos y) (pz : pos z) : LT x z := by
  unfold LE at b
  unfold LT at *
  unfold pos at *
  have u := Nat.mul_lt_mul_of_pos_right a pz
  have v := Nat.mul_le_mul_right x.denom b
  apply Nat.lt_of_mul_lt_mul_right (a:=y.denom)
  grind

theorem between (a : LT x y) (px : pos x) (py : pos y) :
    ∃ z, pos z ∧ LT x z ∧ LT z y := by
  refine ⟨⟨x.num+y.num,x.denom+y.denom⟩,Nat.add_pos_left px _,?_⟩
  unfold LT at *
  simp only
  grind

theorem Below.trans {e f n : Nat} (a : Below x y e n) (b : Below y z f n)
    (py : pos y) : Below x z (e+f) n := by
  unfold Below at *
  have u := Nat.mul_le_mul_right z.denom a
  have v := Nat.mul_le_mul_right x.denom b
  apply Nat.le_of_mul_le_mul_left _ py
  grind

theorem LE.weaken (a : LE x y) (n : Nat) : Below x y 0 n := by
  unfold Below
  simpa using Nat.mul_le_mul_right n (show x.num*y.denom ≤ y.num*x.denom from a)

theorem posLow (hq : 2 ≤ q) (hh : 1 ≤ h) : pos (alphaLow q h) :=
  Nat.mul_pos hh (Nat.pow_pos (by omega))

theorem posHigh (hq : 2 ≤ q) : pos (alphaHigh q) := Nat.pow_pos (by omega)

theorem bounds (hq : 2 ≤ q) (hh : 1 ≤ h) :
    lowerAt (alphaLow q h) (alpha q h) ∧ upperAt (alpha q h) (alphaHigh q) ∧
    ∀ r, lowerAt (L q h r) (alpha q h) ∧ upperAt (alpha q h) (U q h r) := by
  have n := name9 hq hh
  refine ⟨fun _ px a => ⟨px,.inl a⟩,?_,fun r => ⟨fun _ px a => ⟨px,.inr ⟨r,a⟩⟩,?_⟩⟩
  · rintro x ⟨_,a|⟨r,b⟩⟩
    · have c : LE (alphaLow q h) (alphaHigh q) := by
        have d := Nat.mul_le_mul_right (q^2) hh
        have u := Nat.mul_le_mul_left ((q-1)^2) d
        unfold LE alphaLow alphaHigh
        simp only
        simpa using u
      exact lt_le a c (posLow hq hh) (posHigh hq)
    · exact lt_le b (lowerCeiling hq hh (computed r hq hh)) (n.positive r).1 (posHigh hq)
  · rintro x ⟨_,a|⟨i,b⟩⟩
    · exact lt_le a (upperFloor hq hh (computed r hq hh)) (posLow hq hh) (n.positive r).2
    · exact lt_le b (n.cross i r) (n.positive i).1 (n.positive r).2

theorem isReal (hq : 2 ≤ q) (hh : 1 ≤ h) : RealCut (alpha q h) := by
  have n := name9 hq hh
  constructor
  · exact fun x h => h.1
  · refine ⟨⟨0,1⟩,Nat.zero_lt_one,.inl ?_⟩
    change 0*(h*q^2)<(q-1)^2*1
    rw [Nat.zero_mul,Nat.mul_one]
    exact Nat.pow_pos (by omega)
  · refine ⟨alphaHigh q,posHigh hq,fun h' => ?_⟩
    exact Nat.lt_irrefl _ ((bounds hq hh).2.1 _ h')
  · rintro x y px e ⟨py,a|⟨r,b⟩⟩
    · exact ⟨px,.inl (le_lt e a px py)⟩
    · exact ⟨px,.inr ⟨r,le_lt e b px py⟩⟩
  · rintro x ⟨px,a|⟨r,b⟩⟩
    · obtain ⟨y,py,l,g⟩ := between a px (posLow hq hh)
      exact ⟨y,⟨py,.inl g⟩,l⟩
    · obtain ⟨y,py,l,g⟩ := between b px (n.positive r).1
      exact ⟨y,⟨py,.inr ⟨r,g⟩⟩,l⟩

theorem enclose (hq : 2 ≤ q) (hh : 1 ≤ h) (r : Nat)
    (a : Below (L q h r) x 1 (r+1)) (b : Below x (U q h r) 15 (r+1)) :
    near (alpha q h) x (h+17) (r+1) := by
  have n := name9 hq hh
  obtain ⟨p,u⟩ := n.positive r
  obtain ⟨l,g⟩ := (bounds hq hh).2.2 r
  constructor
  · intro y mem
    have f : LE y (U q h r) := Nat.le_of_lt (g y mem)
    have c := ((f.weaken _).trans (n.narrow r) u).trans a p
    unfold Below at c ⊢
    have z := Nat.mul_le_mul_right x.denom (Nat.mul_le_mul_right y.denom
      (show 0+(h+2)+1 ≤ h+17 by omega))
    exact Nat.le_trans c (Nat.add_le_add_left z _)
  · intro y py mem
    have f : LE (L q h r) y := Nat.le_of_not_gt (fun e => mem (l _ py e))
    have c := (b.trans (n.narrow r) u).trans (f.weaken _) p
    rw [show 15+(h+2)+0=h+17 by omega] at c
    exact c

/-- The limit is an actual Dedekind cut. The last clause gives a uniform
error of at most (h+17)/d with k < 16*d^2, hence at most 4*(h+17)/sqrt k. -/
theorem fixedWidth (q h : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    RealCut (alpha q h) ∧ lowerAt (alphaLow q h) (alpha q h) ∧
    upperAt (alpha q h) (alphaHigh q) ∧
    (∀ r, Minimum q r h (tiles q r h) ∧ lowerAt (L q h r) (alpha q h) ∧
      upperAt (alpha q h) (U q h r)) ∧
    (∀ n, Below (U q h ((h+2)*2^n)) (L q h ((h+2)*2^n)) 1 (2^n)) ∧
    ∀ k, 4*threshold q h ≤ k → ∃ d, 0<d ∧ k<16*d^2 ∧
      ∀ B, k ≤ B → ∃ E, Optimal q k h B E ∧ near (alpha q h) (norm q k E) (h+17) d := by
  obtain ⟨a,b,c⟩ := bounds hq hh
  refine ⟨isReal hq hh,a,b,fun r => ⟨computed r hq hh,c r⟩,accuracy hq hh,?_⟩
  intro k hk
  obtain ⟨r,_,e,v⟩ := (theorem9 q h hq hh).2.2 k hk
  refine ⟨r+1,by omega,e,?_⟩
  intro B hb
  obtain ⟨E,f,g,l⟩ := v B hb
  exact ⟨E,f,enclose hq hh r g l⟩
end Line.Gap
#print axioms Line.Gap.fixedWidth

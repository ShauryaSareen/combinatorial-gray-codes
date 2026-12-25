import Moments
open DD Flux BandFlow
namespace Spectral
variable {n k : Nat} {C : List (Word n)} {f : Fn n}

theorem nn (a : Int) : 0≤a*a := by
  by_cases t : 0≤a
  · exact Int.mul_nonneg t t
  simpa only [Int.neg_mul_neg] using Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -a by omega)

theorem sqNN (C : List (Word n)) (f : Fn n) : 0≤sq C f := by
  induction C with
  | nil => exact Int.le_refl _
  | cons x C ih => exact Int.add_nonneg (nn _) ih

theorem quad (C : List (Word n)) (f g : Fn n) (a b : Int) :
    sq C (fun x => a*f x-b*g x) =
    a*a*sq C f + b*b*sq C g - 2*a*b*dot C f g := by
  unfold sq dot
  induction C with
  | nil => simp [Flux.total]
  | cons x C ih => simp only [Flux.total,ih];grind

theorem cauchy (C : List (Word n)) (f g : Fn n) :
    dot C f g*dot C f g ≤ sq C f*sq C g := by
  induction C with
  | nil => exact Int.le_refl _
  | cons x C ih =>
    have t := sqNN C (fun y => g x*f y-f x*g y)
    rw [quad] at t
    have e : sq (x::C) f*sq (x::C) g-dot (x::C) f g*dot (x::C) f g =
        sq C f*sq C g-dot C f g*dot C f g+
        (g x*g x*sq C f+f x*f x*sq C g-2*g x*f x*dot C f g) := by
      simp only [sq,dot,Flux.total];grind
    omega

def bound (n k : Nat) : Int := ((k:Int)-1)*(n-(k:Int)-2)

theorem gap (h : Full C) (l : Layer (k+1) f) (b : Balanced C f) :
    sq C (U f) ≤ bound n (k+1)*sq C f := by
  induction k generalizing f with
  | zero =>
    rw [vanish h l b]
    have t : U (fun _ : Word n => (0:Int))=fun _ => (0:Int) := by
      funext x;simp [U,op,step,totalZero]
    rw [t];simp [sq,dot,totalZero]
  | succ k ih =>
    have m := ih (down l) (balancedD h l b)
    have j := cauchy C (U (D f)) f
    rw [adj h] at j
    change sq C (D f)*sq C (D f) ≤ _ at j
    have s := Int.le_trans j (Int.mul_le_mul_of_nonneg_right m (sqNN C f))
    have d : sq C (D f)≤bound n (k+1)*sq C f := by
      by_cases w : sq C (D f)=0
      · rw [w] at m
        by_cases y : bound n (k+1)<0
        · have l0 := sqNN C f
          have : k+1≥n-1 := by
            apply Nat.le_of_not_gt;intro p
            exact Int.not_lt_of_ge (Int.mul_nonneg (by omega : 0≤((k+1:Nat):Int)-1)
              (by omega : 0≤(n:Int)-((k+1:Nat):Int)-2)) y
          have t := norm h l
          have u := sqNN C (U f)
          have v : sq C f=0 := by
            by_cases c : 0<sq C f
            · have := Int.mul_neg_of_neg_of_pos (by omega : (n:Int)-2*((k+1+1:Nat):Int)<0) c
              omega
            omega
          rw [v,w,Int.mul_zero];omega
        rw [w];exact Int.mul_nonneg (by omega) (sqNN C f)
      have := sqNN C (D f)
      apply Int.le_of_mul_le_mul_left (a:=sq C (D f)) _ (by omega)
      rw [Int.mul_left_comm,←Int.mul_assoc];exact s
    have q := norm h l
    have z : bound n (k+1+1)*sq C f=
        bound n (k+1)*sq C f+((n:Int)-2*((k+1+1:Nat):Int))*sq C f := by
      simp only [bound,Int.natCast_add,Int.natCast_one];grind
    omega

theorem invariantGap {hn : 0<n} (h : Full C) (l : Layer (k+1) f)
    (r : Invariant hn f) (z : Flux.total f C=0) (g : Fn n) :
    dot C (U f) g*dot C (U f) g≤bound n (k+1)*sq C f*sq C g :=
  Int.le_trans (cauchy _ _ _) (Int.mul_le_mul_of_nonneg_right
    (gap h l (balanced h l r z)) (sqNN _ _))
end Spectral

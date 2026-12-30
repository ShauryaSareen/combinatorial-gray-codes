import MixedAvg
namespace Mixed
open Multiplier
set_option maxHeartbeats 2100000
variable {g : Nat → Int} {m e h : Nat} {c : Int} {a : Nat → Nat}

def Til (g : Nat → Int) (a : Nat → Nat) :=
  ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0

theorem Setup.md (s : Setup g e h m c) : m∣262116 := by
  apply Nat.dvd_trans (show m∣2*h by rw [s.modulus];exact Nat.dvd_mul_left m e)
  rcases s.scope with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem center (s : Setup g e h m c) (til : Til g a) (x t v : Nat) (hv : v=1 ∨ v=5) :
    isum (fun i => avg g 262116 (6*(e*(a i+262115*x))) (t+v*(e*(a i+262115*x)))) 18 = 0 := by
  unfold avg
  rw [swap]
  refine Eq.trans (ext (g:=fun _ => 0) ?_) (by simp [const])
  intro k _
  let u := (v+6*k)*e
  have cp : u.Coprime 18 := by
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [show 18=6*3 by decide,Nat.coprime_mul_iff_right]
      constructor
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_left]
        rcases hv with rfl|rfl <;> decide
      rw [show 6*k=3*(2*k) by omega,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_left]
      rcases hv with rfl|rfl <;> decide
    rcases s.mult with ⟨rfl,_⟩|rfl <;> decide
  have pos : 0<u := Nat.mul_pos (by omega) (by rcases s.mult with ⟨rfl,_⟩|rfl <;> decide)
  refine Eq.trans (ext ?_) (til u pos cp (t+u*(262115*x)))
  intro i _
  congr 1
  rw [Nat.add_right_comm t (u*_)]
  rw [Nat.add_assoc t (u*_),←Nat.mul_add]
  unfold u
  rw [Nat.mul_assoc (v+6*k) e, Nat.add_mul v (6*k), Nat.mul_right_comm 6 k, Nat.add_assoc]

theorem center_weight (md : m∣262116) (x y z : Nat) :
    weight m (z+262115*x) y = weight m z (x+y) := by
  have drop (w : Nat) : (w+262116*x)%m=w%m :=
    by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd md x),Nat.add_zero,Nat.mod_mod]
  have eq : (z+262115*x)%m=y%m ↔ z%m=(x+y)%m := by
    constructor
    · intro r
      rw [←drop z,show z+262116*x=x+(z+262115*x) by omega,Nat.add_mod,r,←Nat.add_mod]
    intro r
    rw [Nat.add_mod,r,←Nat.add_mod,show x+y+262115*x=y+262116*x by omega,drop]
  unfold weight
  simp only [eq]

theorem count_weight (m x : Nat) (a : Nat → Nat) :
    isum (fun i => weight m (a i) x) 18=H m a x := by
  suffices ∀ n, isum (fun i => weight m (a i) x) n =
      Int.ofNat (Net.sum (fun i => if a i%m=x%m then 1 else 0) n) from this 18
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum, Net.sum,ih]
    unfold weight
    split <;> simp

def D (m h : Nat) (c : Int) (a : Nat → Nat) (x : Nat) :=
   H m a x + c * H m a (x+h)

theorem weighted_count (s : Setup g e h m c) (x : Nat) (a : Nat → Nat) :
    isum (fun i => w m h c (a i+262115*x)) 18 =
      2*D m h c a x - D m h c a (x+87372) - D m h c a (x+174744) := by
  simp only [w,center_weight s.md, add,sub,scale,count_weight,D,Nat.add_zero,←Nat.add_assoc]
  rcases s.scope with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> omega

theorem vanish (s : Setup g e h m c) (til : Til g a) (nz : ∃ t, g t ≠0) (x : Nat) :
    2*D m h c a x - D m h c a (x+87372) - D m h c a (x+174744) = 0 := by
  obtain ⟨t,ht⟩ := nz
  have r := center s til x t 1 (.inl rfl)
  have q := center s til x t 5 (.inr rfl)
  simp only [Nat.one_mul] at r
  have z := congrArg (fun y => y + isum (fun i => avg g 262116 (6*(e*(a i+262115*x))) (t+5*(e*(a i+262115*x)))) 18) r
  change _ + _ = 0 + _ at z
  conv at z => rhs; rw [q]
  rw [←add] at z
  simp only [weighted s, scale,weighted_count s,Int.add_zero] at z
  exact (Int.mul_eq_zero.mp z).resolve_left (by omega)

theorem Hmod {x y : Nat} (a : Nat → Nat) (eq : x%m=y%m) : H m a x=H m a y := by
  unfold H;rw [eq]

theorem isolated (s : Setup g e h m c) (til : Til g a) (nz : ∃ t, g t ≠0) (x : Nat) :
    D m h c a x = D m h c a (x+87372) := by
  have r := vanish s til nz x
  have q := vanish s til nz (x+87372)
  have p : Per (D m h c a) 262116 := by
    intro u
    unfold D
    rw [Nat.add_right_comm u 262116 h]
    have step (y : Nat) : H m a (y+262116)=H m a y :=
      Hmod a (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd s.md,Nat.add_zero,Nat.mod_mod])
    rw [step,step]
  rw [show x+87372+87372=x+174744 by omega,show x+87372+174744=x+262116 by omega,p] at q
  omega


theorem lower (a : Nat → Nat) (x : Nat) {k : Nat} (hk : k=65529 ∨ k=81) :
    D (2*k) 65529 1 a x = H k a x := by
  unfold D
  rw [Int.one_mul,←count_weight,←count_weight,←count_weight,←add]
  apply ext
  intro i _
  unfold weight
  split <;> split <;> split <;> rcases hk with rfl|rfl <;> omega

theorem full {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+131058) = -g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (z : ∀ t, isum (fun k => g (t + 324*k)) 809 = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 262116 a x - H 262116 a (x+131058) =
    H 262116 a (x+87372) - H 262116 a (x+218430) := by
  have s : Setup g 1 131058 262116 (-1) :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,z⟩,rfl⟩
  have r := isolated s til nz x
  unfold D at r
  rw [show x+87372+131058=x+218430 by omega] at r
  omega

theorem half {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+65529) = -g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (z : ∀ t, isum (fun k => g (t + 324*k)) 809 = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 131058 a x - H 131058 a (x+65529) =
    H 131058 a (x+87372) - H 131058 a (x+152901) := by
  have s : Setup g 1 65529 131058 (-1) :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inr ⟨rfl,.inl rfl⟩,.inl ⟨rfl,z⟩,rfl⟩
  have r := isolated s til nz x
  unfold D at r
  rw [show x+87372+65529=x+152901 by omega] at r
  omega

theorem quarter {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+65529) = g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (z : ∀ t, isum (fun k => g (t + 324*k)) 809 = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 65529 a x = H 65529 a (x+87372) := by
  have s : Setup g 1 65529 131058 1 :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inr ⟨rfl,.inr rfl⟩,.inl ⟨rfl,z⟩,rfl⟩
  have r := isolated s til nz x
  have k : 65529=65529 ∨ 65529=81 := by decide
  rw [←lower a x k,←lower a (x+87372) k]
  exact r

theorem pureFull {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+131058) = -g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 324 a x - H 324 a (x+131058) =
    H 324 a (x+87372) - H 324 a (x+218430) := by
  have s : Setup g 809 131058 324 (-1) :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inl ⟨rfl,rfl⟩,.inr rfl,rfl⟩
  have r := isolated s til nz x
  unfold D at r
  rw [show x+87372+131058=x+218430 by omega] at r
  omega

theorem pureHalf {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+65529) = -g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 162 a x - H 162 a (x+65529) =
    H 162 a (x+87372) - H 162 a (x+152901) := by
  have s : Setup g 809 65529 162 (-1) :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inr ⟨rfl,.inl rfl⟩,.inr rfl,rfl⟩
  have r := isolated s til nz x
  unfold D at r
  rw [show x+87372+65529=x+152901 by omega] at r
  omega

theorem pureQuarter {g : Nat → Int} {a : Nat → Nat} (p : ∀ t, g (t+262116) = g t)
    (sgn : ∀ t, g (t+65529) = g t)
    (tri : ∀ t, g t + g (t+87372) + g (t+174744) = 0)
    (til : ∀ u : Nat, 0<u → u.Coprime 18 → ∀ t, isum (fun i => g (t+u*a i)) 18 = 0)
    (nz : ∃ t, g t ≠ 0) (x : Nat) :
    H 81 a x = H 81 a (x+87372) := by
  have s : Setup g 809 65529 162 1 :=
    ⟨p,(by intro t;rw [sgn];simp),tri,.inr ⟨rfl,.inr rfl⟩,.inr rfl,rfl⟩
  have r := isolated s til nz x
  have k : 81=65529 ∨ 81=81 := by decide
  rw [←lower a x k,←lower a (x+87372) k]
  exact r

end Mixed
#check @Mixed.full
#print axioms Mixed.full
#check @Mixed.half
#print axioms Mixed.half
#check @Mixed.quarter
#print axioms Mixed.quarter
#check @Mixed.pureFull
#print axioms Mixed.pureFull
#check @Mixed.pureHalf
#print axioms Mixed.pureHalf
#check @Mixed.pureQuarter
#print axioms Mixed.pureQuarter

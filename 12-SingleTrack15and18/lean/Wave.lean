import Init
namespace Wave
abbrev Bit := Bool
def diff (f : Nat → Bit) (t : Nat) := f t != f (t+1)
def integrate (b : Nat → Bit) : Nat → Bit
| 0 => false
| t+1 => (integrate b t ^^ b t)
def Tiling {n : Nat} (b : Nat → Bit) (a : Fin n → Nat) :=
 ∀ t, ∃ i, b (t+a i) = true ∧ ∀ j, b (t+a j) = true → j = i
def Flip {n : Nat} (f : Nat → Bit) (a : Fin n → Nat) :=
 ∀ t, ∃ i, f (t+a i) ≠ f (t+1+a i) ∧ ∀ j, f (t+a j) ≠ f (t+1+a j) → j = i
def Period {α : Type} (f : Nat → α) (P : Nat) := ∀ t, f (t+P) = f t

theorem flip_iff {n : Nat} (f : Nat → Bit) (a : Fin n → Nat) :
 Flip f a ↔ Tiling (diff f) a := by
 simp only [Flip,Tiling,diff,bne_iff_ne,show ∀ t i, t+1+a i=t+a i+1 from by intros; omega]

theorem recover (b : Nat → Bit) : diff (integrate b) = b := by
 funext t
 simp only [diff,integrate]
 cases integrate b t <;> cases b t <;> rfl

theorem shift (f : Nat → Bit) (P : Nat) (h : Period (diff f) P) (t : Nat) :
 (f (t+P) ^^ f t) = (f P ^^ f 0) := by
 induction t with
 | zero => simp
 | succ t ih =>
   have e := h t
   simp only [diff] at e
   rw [show t.succ+P=t+P+1 by omega]
   change (f (t+P+1) ^^ f (t+1)) = _
   rw [← ih]
   cases a : f (t+P+1) <;> cases b : f (t+P) <;> cases c : f t <;>
     cases d : f (t+1) <;> simp_all

theorem cyclic {P : Nat} {b : Nat → Bit} (h : Period b P) :
 Period (integrate b) P ↔ integrate b P = false := by
 constructor
 · intro g; simpa [integrate] using g 0
 intro e t
 have w := shift (integrate b) P (by rwa [recover]) t
 rw [e,show integrate b 0 = false from rfl] at w
 cases a : integrate b (t+P) <;> cases c : integrate b t <;> simp_all

theorem integral_flip {n : Nat} (b : Nat → Bit) (a : Fin n → Nat) :
 Flip (integrate b) a ↔ Tiling b a := by rw [flip_iff,recover]

-- A periodic binary projection of a track with injective rows.
-- fibres is the list of observed multiplicities over all projection values.
theorem residue_bound (C r : Nat) (hr : 0 < r) (fibres : List Nat)
    (limit : ∀ k ∈ fibres, k ≤ C) (mult : ∀ k ∈ fibres, r ∣ k) :
    fibres.sum + fibres.length * (C % r) ≤ fibres.length * C := by
 induction fibres with
 | nil => simp
 | cons k l ih =>
   have km := mult k (by simp)
   have kl := limit k (by simp)
   have t := ih (fun x hx => limit x (by simp [hx])) (fun x hx => mult x (by simp [hx]))
   have c : k + C % r ≤ C := by
     obtain ⟨z,hz⟩ := km
     have a := Nat.mul_le_mul_left r ((Nat.le_div_iff_mul_le hr).2 (show z*r≤C by rw [Nat.mul_comm,← hz];exact kl))
     have b := Nat.mod_add_div C r
     omega
   simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
   omega

theorem candidates15 (P : Nat) (h : 30 ∣ P) (a : 32730 < P) (b : P ≤ 2^15) :
 P=32760 := by omega
theorem candidates18 (P : Nat) (h : 36 ∣ P) (a : 262044 < P) (b : P ≤ 2^18) :
 P=262080 ∨ P=262116 := by omega

end Wave
#check @Wave.flip_iff
#check @Wave.recover
#check @Wave.integral_flip
#check @Wave.cyclic
#check @Wave.shift
#check @Wave.residue_bound
#check @Wave.candidates15
#check @Wave.candidates18
#print axioms Wave.flip_iff
#print axioms Wave.recover
#print axioms Wave.integral_flip
#print axioms Wave.cyclic
#print axioms Wave.shift
#print axioms Wave.residue_bound
#print axioms Wave.candidates15
#print axioms Wave.candidates18

import Init
set_option maxHeartbeats 10000000
namespace Net
abbrev Stage := Nat × Nat
def mask (n : Nat) := (1 <<< n) - 1
@[simp] theorem bitmask (n t : Nat) : (mask n).testBit t = decide (t < n) := by
 simp [mask,Nat.shiftLeft_eq]

def safe (N : Nat) (s : Stage) : Bool :=
 ((s.2 <<< s.1) &&& s.2 == 0) && ((s.2 <<< s.1) >>> N == 0)
def step (s : Stage) (x : Nat) :=
 let z := (x ^^^ (x >>> s.1)) &&& s.2
 x ^^^ (z ||| (z <<< s.1))
def dst (s : Stage) (t : Nat) :=
 if s.2.testBit t then s.1+t
 else if t ≥ s.1 ∧ s.2.testBit (t-s.1) then t-s.1 else t

theorem disjoint {s : Stage} {N : Nat} (e : safe N s) (t : Nat) (b : s.2.testBit t) :
 ¬(t ≥ s.1 ∧ s.2.testBit (t-s.1)) := by
 simp only [safe,Bool.and_eq_true,beq_iff_eq] at e
 have h := congrArg (fun x : Nat => x.testBit t) e.1
 simpa [b] using h

theorem inv {s : Stage} {N : Nat} (e : safe N s) (t : Nat) :
 dst s (dst s t) = t := by
 unfold dst
 split
 · rename_i a
   have h : ¬s.2.testBit (s.1+t) := fun b => disjoint e _ b ⟨by omega,by simpa⟩
   simp [h,a]
 · split
   · rename_i h
     simp [h.2];omega
   · simp_all

theorem range {s : Stage} {N t : Nat} (e : safe N s) (h : t<N) : dst s t<N := by
 unfold dst
 split
 · rename_i b
   simp only [safe,Bool.and_eq_true,beq_iff_eq] at e
   apply Classical.byContradiction; intro he
   have z := congrArg (fun x : Nat => x.testBit (s.1+t-N)) e.2
   simp only [Nat.testBit_shiftRight,show N+(s.1+t-N)=s.1+t by omega] at z
   simp [b] at z
 · split <;> omega

theorem transport {s : Stage} {N : Nat} (e : safe N s) (x t : Nat) :
 (step s x).testBit t = x.testBit (dst s t) := by
 simp only [step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,dst]
 by_cases a : s.2.testBit t
 · have b := disjoint e _ a
   by_cases h : t ≥ s.1
   · have z : ¬s.2.testBit (t-s.1) := fun w => b ⟨h,w⟩
     simp [a,z]
   · simp [a,h]
 · by_cases h : t ≥ s.1
   · by_cases z : s.2.testBit (t-s.1) <;> simp [a,h,z,show s.1+(t-s.1)=t by omega,Bool.xor_comm]
   · simp [a,h]

def route (L : List Stage) (x : Nat) := L.foldr step x
def pos (L : List Stage) (t : Nat) := L.foldl (fun i s => dst s i) t
theorem network {N : Nat} (L : List Stage) (e : L.all (safe N)) (x t : Nat) :
 (route L x).testBit t = x.testBit (pos L t) := by
 induction L generalizing t with
 | nil => rfl
 | cons s l ih =>
   simp only [List.all_cons,Bool.and_eq_true] at e
   exact (transport e.1 (route l x) t).trans (ih e.2 _)

theorem permutation {N : Nat} (L : List Stage) (e : L.all (safe N)) (t : Nat) (h : t<N) :
 pos L t<N ∧ ∀ u, pos L t = pos L u → t=u := by
 induction L generalizing t with
 | nil => exact ⟨h,fun _ z => z⟩
 | cons s l ih =>
   simp only [List.all_cons,Bool.and_eq_true] at e
   obtain ⟨b,c⟩ := ih e.2 (dst s t) (range e.1 h)
   refine ⟨b,fun u hu => ?_⟩
   simpa only [inv e.1] using congrArg (dst s) (c (dst s u) hu)

def binary (N i x : Nat) : Bool :=
 (((x ^^^ (x <<< (1 <<< i))) &&& mask N) == (mask N ^^^ mask (1 <<< i)))
theorem counter {N i x : Nat} (h : binary N i x) (t : Nat) (ht : t<N) :
 x.testBit t = t.testBit i := by
 induction t using Nat.strongRecOn with
 | ind t ih =>
   simp only [binary,beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul] at h
   have w := congrArg (fun y : Nat => y.testBit t) h
   simp only [← Nat.shiftLeft_eq,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft,bitmask,ht,decide_true,Bool.and_true] at w
   by_cases a : t<2^i
   · simp [a,Nat.not_le.mpr a] at w
     exact w.trans (Nat.testBit_lt_two_pow a).symm
   · have p : 0<2^i := Nat.pow_pos (by decide)
     have r := ih (t-2^i) (by omega) (by omega)
     have l := Nat.testBit_two_pow_add_eq (t-2^i) i
     rw [show 2^i+(t-2^i)=t by omega] at l
     simp [a,Nat.le_of_not_gt a,r] at w
     rw [l]
     cases b : (t-2^i).testBit i <;> simp_all
end Net

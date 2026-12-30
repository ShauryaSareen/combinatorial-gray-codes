import Net
namespace Net
set_option maxHeartbeats 5000000
abbrev Data := List (Nat × Nat)
def get (l : Data) (i : Nat) := (l[i]?.getD (0,0)).1
def sample (P f a : Nat) := (f ||| (f <<< P)) >>> a
def changes (P f a : Nat) :=
 let x := sample P f a
 (x ^^^ (x >>> 1)) &&& mask P
def union (P f : Nat) : Data → Nat
 | [] => 0
 | h::l => changes P f h.1 ||| union P f l
def valid (P N f : Nat) (L : List Stage) (i : Nat) : Data → Bool
 | [] => true
 | h::l => (h.1 < P) && binary N i h.2 &&
     ((route L h.2 &&& mask P) == (sample P f h.1 &&& mask P)) &&
     ((changes P f h.1 &&& union P f l) == 0) &&
     valid P N f L (i+1) l
def check (n P f : Nat) (L : List Stage) (l : Data) :=
 (l.length == n) && (P ≤ 2^n) && (0<P) && ((f >>> P) == 0) &&
 (L.all (safe (2^n))) && (union P f l == mask P) && valid P (2^n) f L 0 l

theorem sample_ok {P f a t : Nat} (hf : f >>> P = 0) (ha : a<P) (ht : t≤P) :
 (sample P f a).testBit t = f.testBit ((t+a)%P) := by
 simp only [sample,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
 rw [Nat.add_comm a t]
 by_cases h : t+a<P
 · simp [Nat.mod_eq_of_lt h,Nat.not_le.mpr h]
 · have c := congrArg (fun x : Nat => x.testBit (t+a-P)) hf
   simp only [Nat.testBit_shiftRight,show P+(t+a-P)=t+a by omega,Nat.zero_testBit] at c
   rw [Nat.mod_eq_sub_mod (by omega : P≤t+a),Nat.mod_eq_of_lt (by omega : t+a-P<P)]
   simp [c,show P≤t+a by omega]

theorem changed {P f t a : Nat} (hf : f >>> P = 0) (ha : a<P) (ht : t<P) :
 (changes P f a).testBit t = true ↔
 f.testBit ((t+a)%P) ≠ f.testBit ((t+1+a)%P) := by
 simp only [changes,Nat.testBit_and,bitmask,ht,decide_true,Bool.and_true,Nat.testBit_xor,
   Nat.testBit_shiftRight, Nat.add_comm 1 t,sample_ok hf ha (Nat.le_of_lt ht),
   sample_ok hf ha (show t+1≤P by omega)]
 cases f.testBit ((t+a)%P) <;> cases f.testBit ((t+1+a)%P) <;> decide

theorem member {P N f i : Nat} {L : List Stage} {l : Data}
 (v : valid P N f L i l) (j : Nat) (hj : j<l.length) :
 get l j<P ∧ ((changes P f (get l j)) &&& union P f l)=changes P f (get l j) := by
 induction l generalizing i j with
 | nil => simp at hj
 | cons h l ih =>
   simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
   cases j with
   | zero =>
     change h.1<P ∧ _
     refine ⟨v.1.1.1.1,?_⟩
     apply Nat.eq_of_testBit_eq; intro t
     change (changes P f h.1 &&& (changes P f h.1 ||| union P f l)).testBit t = _
     simp only [Nat.testBit_and,Nat.testBit_or]
     change _ = (changes P f h.1).testBit t
     cases (changes P f h.1).testBit t <;> simp
   | succ j =>
     obtain ⟨a,b⟩ := ih v.2 j (by simpa using hj)
     change get l j<P ∧ (changes P f (get l j) &&& (changes P f h.1 ||| union P f l))=_
     refine ⟨a,?_⟩
     apply Nat.eq_of_testBit_eq; intro t
     have r := congrArg (fun x : Nat => x.testBit t) b
     change _ = (changes P f (get l j)).testBit t
     simp only [Nat.testBit_and,Nat.testBit_or] at r ⊢
     cases e : (changes P f (get l j)).testBit t <;> simp_all

theorem single {P N f i t : Nat} {L : List Stage} {l : Data}
 (v : valid P N f L i l) (b : (union P f l).testBit t) :
 ∃ j, j<l.length ∧ (changes P f (get l j)).testBit t ∧
 ∀ k, k<l.length → (changes P f (get l k)).testBit t → k=j := by
 induction l generalizing i with
 | nil => simp [union] at b
 | cons h l ih =>
   simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
   have z := congrArg (fun x : Nat => x.testBit t) v.1.2
   simp only [Nat.testBit_and,Nat.zero_testBit] at z
   simp only [union,Nat.testBit_or] at b
   by_cases h0 : (changes P f h.1).testBit t
   · refine ⟨0,by simp,h0,?_⟩
     rintro (_|k) hk w
     · rfl
     have u := congrArg (fun x : Nat => x.testBit t) (member v.2 k (by simpa using hk)).2
     change (changes P f (get l k)).testBit t = true at w
     simp [w] at u
     simp [h0,u] at z
   · simp [h0] at b
     obtain ⟨j,a,d,r⟩ := ih v.2 b
     refine ⟨j+1,by simpa,d,?_⟩
     rintro (_|k) hk w
     · exact False.elim (h0 w)
     · exact congrArg Nat.succ (r k (by simpa using hk) w)

theorem value {P N f i t : Nat} {L : List Stage} {l : Data}
 (v : valid P N f L i l) (hf : f >>> P = 0) (hs : L.all (safe N))
 (ht : t<P) (hP : P≤N) (j : Nat) (hj : j<l.length) :
 f.testBit ((t+get l j)%P) = (pos L t).testBit (i+j) := by
 induction l generalizing i j with
 | nil => simp at hj
 | cons h l ih =>
   simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
   cases j with
   | zero =>
     have r := congrArg (fun y : Nat => y.testBit t) v.1.1.2
     simp only [Nat.testBit_and,bitmask,ht,decide_true,Bool.and_true,
       network L hs,sample_ok hf v.1.1.1.1 (Nat.le_of_lt ht),
       counter v.1.1.1.2 _ (permutation L hs t (by omega)).1] at r
     exact r.symm
   | succ j =>
     rw [show i+j.succ=i+1+j by omega]
     exact ih v.2 j (by simpa using hj)

/-- Forward offsets. The index t=P-1 includes closure. -/
def Attains (n P : Nat) : Prop :=
 ∃ (f : Nat → Bool) (a : Nat → Nat), 0<P ∧ (∀ i, i<n → a i<P) ∧
 (∀ t u, t<P → u<P → (∀ i, i<n → f ((t+a i)%P)=f ((u+a i)%P)) → t=u) ∧
 (∀ t, t<P → ∃ i, i<n ∧ f ((t+a i)%P) ≠ f ((t+1+a i)%P) ∧
   ∀ j, j<n → f ((t+a j)%P) ≠ f ((t+1+a j)%P) → j=i)

theorem sound {n P f : Nat} {L : List Stage} {l : Data} (h : check n P f L l) :
 Attains n P := by
 simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨rfl,hP⟩,hp⟩,hf⟩,hs⟩,hu⟩,v⟩ := h
 refine ⟨f.testBit,get l,hp,fun j hj => (member v j hj).1,?_,?_⟩
 · intro t u ht hu' e
   apply (permutation L hs t (by omega)).2 u
   apply Nat.eq_of_testBit_eq
   intro j
   by_cases hj : j<l.length
   · have r := e j hj
     rw [value v hf hs ht hP j hj,value v hf hs hu' hP j hj,Nat.zero_add] at r
     exact r
   · have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hj)
     rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permutation L hs t (by omega)).1 a),
         Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permutation L hs u (by omega)).1 a)]
 · intro t ht
   obtain ⟨j,hj,d,r⟩ := single (t:=t) v (by simp [hu,ht])
   exact ⟨j,hj,(changed hf (member v j hj).1 ht).mp d,
     fun k hk w => r k hk ((changed hf (member v k hk).1 ht).mpr w)⟩
end Net
#print axioms Net.sound

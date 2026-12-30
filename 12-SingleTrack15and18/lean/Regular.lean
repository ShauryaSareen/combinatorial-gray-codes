import TrackModel
import RegularCert15
import RegularCert18
open Net
namespace Regular
set_option maxHeartbeats 5000000

def Track (n P : Nat) (f : Nat → Bool) (a : Nat → Nat) :=
 0<P ∧ (∀ i, i<n → a i<P) ∧
 (∀ t u, t<P → u<P → (∀ i, i<n → f ((t+a i)%P)=f ((u+a i)%P)) → t=u) ∧
 (∀ t, t<P → ∃ i, i<n ∧ f ((t+a i)%P) ≠ f ((t+1+a i)%P) ∧
   ∀ j, j<n → f ((t+a j)%P) ≠ f ((t+1+a j)%P) → j=i)

def Grid (n P : Nat) :=
  ∃ (r : Nat) (c : Bool) (f : Nat → Bool), 0 < r ∧
    P = (if c then 2 else 1) * (r*n) ∧
    Track n P f (fun i => r*i) ∧
    ∀ t, f ((t + r*n)%P) = (f (t%P) ^^ c)

theorem gridAttains {n P : Nat} (h : Grid n P) : Attains n P := by
  obtain ⟨r,_,f,_,_,h,_⟩ := h
  exact ⟨f,fun i => r*i,h⟩

theorem pack (n P : Nat) (w : Nat → Nat → Bool)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i = w u i) → t=u) : P≤2^n := by
 let e := fun t j => if enc (w t) n=j then 1 else 0
 have u (t) (_ : t<P) : sum (e t) (2^n)=1 := by
   apply one (small (w t) n) (by simp [e])
   · intro i _;simp [e];split <;> decide
   · intro i _;simp [e];exact Eq.symm
 have v (j) (_ : j<2^n) : sum (fun t => e t j) P≤1 := by
   apply unique
   · intro i _;simp [e];split <;> decide
   · intro t r ht hr x y; simp [e] at x y
     exact sep t r ht hr (agree _ _ n (x.trans y.symm))
 have h := sumle v
 rw [←swap e,total u,Nat.mul_one] at h
 exact h

theorem omitted {n P r : Nat} {f : Nat → Bool}
    (t : Track n P f (fun i => r*i)) (b : Nat) (hb : b ≤ n)
    (z : Nat → Nat → Bool) (bits : ∀ k i, i<b → z k i = k.testBit i)
    (d : Nat) (dp : 0<d) (ds : d<P)
    (holds : ∀ s k, (∀ i, i<n → f ((s+r*i)%P)=z k i) →
        ∀ i, i<n → f ((s+d+r*i)%P)=z k i) :
    P+2^b ≤ 2^n := by
  have dis (s k : Nat) (hs : s<P) (h : ∀ i, i<n → f ((s+r*i)%P)=z k i) : False := by
    have eq := t.2.2.1 s ((s+d)%P) hs (Nat.mod_lt _ t.1) (fun i hi => by
      rw [Nat.mod_add_mod]; exact (h i hi).trans (holds s k h i hi).symm)
    by_cases x : s+d<P
    · rw [Nat.mod_eq_of_lt x] at eq;omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
  apply pack n _ (fun s i => if s<P then f ((s+r*i)%P) else z (s-P) i)
  intro s u hs hu eq
  by_cases a : s<P <;> by_cases h : u<P <;> simp only [a,h,if_true,if_false] at eq
  · exact t.2.2.1 s u a h eq
  · exact (dis _ _ a eq).elim
  · exact (dis u (s-P) h (fun i hi => (eq i hi).symm)).elim
  · have e : s-P = u-P := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases l : i<b
      · rw [← bits _ i l,← bits _ i l]
        exact eq i (by omega)
      · have m := Nat.pow_le_pow_right (by decide : 0<2) (show b≤i by omega)
        rw [Nat.testBit_lt_two_pow (by omega : s-P<2^i),Nat.testBit_lt_two_pow (by omega : u-P<2^i)]
    omega


theorem fifteen {P : Nat} (g : Grid 15 P) : P ≤ 32730 := by
  have div := divides (gridAttains g)
  obtain ⟨r,c,f,rp,per,t,anti⟩ := g
  let z := fun k i : Nat => k.testBit (i%5) ^^ (decide (5≤i ∧ i<10) && c)
  have bd : P+2^5 ≤ 2^15 := by
    apply omitted t 5 (by decide) z _ (r*10) (by omega) (by cases c <;> simp_all only [if_true,Bool.false_eq_true,if_false] <;> omega)
    · intro s k h i hi
      by_cases a : i<5
      · rw [Nat.add_assoc,← Nat.mul_add,h _ (by omega)]
        have l : (10+i)%5 = i%5 := by omega
        simp [z,l,show ¬(10+i<10) by omega,show ¬(5≤i) by omega]
      · have e : s+r*10+r*i = s+r*(i-5)+r*15 := by
          rw [Nat.add_assoc, Nat.add_assoc s (r*(i-5)),← Nat.mul_add,← Nat.mul_add,show 10+i=i-5+15 by omega]
        rw [e, anti, h _ (by omega)]
        have l : (i-5)%5 = i%5 := by omega
        by_cases b : i<10
        · simp [z,l,show 5≤i ∧ i<10 by omega,show ¬(5≤i-5) by omega]
        · simp [z,l,show 5≤i-5 ∧ i-5<10 by omega,show ¬(i<10) by omega]
    · intro k i h
      simp [z,Nat.mod_eq_of_lt h,show ¬(5≤i) by omega]
  omega

theorem signedOdd {n r P : Nat} {f : Nat → Bool} (np : 0<n)
    (t : Track n P f (fun i => r*i)) (size : P=2*(r*n))
    (anti : ∀ u, f ((u+r*n)%P) = !f (u%P)) : r%2=1 := by
  let F := fun i => f (i%P)
  have a (i) : F (i+r*n) = !F i := anti i
  have d (i) : delta F (i+r*n) = delta F i := by
    rw [delta,delta,a,show i+r*n+1=i+1+r*n by omega,a]
    cases F i <;> cases F (i+1) <;> decide
  let e := fun s i => delta F (s+r*i)
  have eq (s i) : e s i=1 ↔ f ((s+r*i)%P) ≠ f ((s+1+r*i)%P) := by
    simp [e,delta,F,show s+r*i+1=s+1+r*i by omega]
  have u (s) (hs : s<r*n) : sum (e s) n=1 := by
    obtain ⟨i,hi,b,y⟩ := t.2.2.2 s (by omega)
    apply one hi ((eq s i).mpr b) _ (fun j hj z => y j hj ((eq s j).mp z))
    intro j _;unfold e delta;cases (F (s+r*j) != F (s+r*j+1)) <;> decide
  have v (i) (_ : i<n) : sum (fun s => e s i) (r*n)=sum (delta F) (r*n) := slide _ _ d _
  have b := swap e (r*n) n
  rw [total u,total v,Nat.mul_one,Nat.mul_comm r] at b
  have q := Nat.eq_of_mul_eq_mul_left np b
  have w := parity F (r*n)
  rw [show F (r*n) = !F 0 by simpa using a 0,Nat.mul_comm r n,← q] at w
  cases h : F 0 <;> simp [h] at w <;> omega

theorem eighteen {P : Nat} (g : Grid 18 P) : P ≤ 262044 := by
  have up := optimum18.2 P (gridAttains g)
  obtain ⟨r,c,f,rp,per,t,anti⟩ := g
  cases c with
  | true =>
    simp only [if_true] at per
    have odd := signedOdd (by decide : 0<18) t per (by simpa using anti)
    omega
  | false =>
    simp only [Bool.false_eq_true,if_false,Nat.one_mul] at per
    have b : P+2^9 ≤ 2^18 := by
      apply omitted t 9 (by decide) (fun k i => k.testBit (i%9)) _ (r*9) (by omega) (by omega)
      · intro s k h i hi
        by_cases a : i<9
        · rw [Nat.add_assoc,← Nat.mul_add,h _ (by omega), show (9+i)%9=i%9 by omega]
        · have e : s+r*9+r*i=s+r*(i-9)+r*18 := by
            rw [Nat.add_assoc, Nat.add_assoc s (r*(i-9)),← Nat.mul_add,← Nat.mul_add,show 9+i=i-9+18 by omega]
          rw [e,anti,h _ (by omega),show (i-9)%9=i%9 by omega]
          simp
      · intro k i h
        simp [Nat.mod_eq_of_lt h]
    omega
theorem certified {n P f : Nat} {L : List Stage} {l : Data} (h : check n P f L l) :
 Track n P f.testBit (get l) := by
 simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨rfl,hP⟩,hp⟩,hf⟩,hs⟩,hu⟩,v⟩ := h
 refine ⟨hp,fun j hj => (member v j hj).1,?_,?_⟩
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

theorem regularData {n P r f : Nat} {L : List Stage} {l : Data}
    (h : check n P f L l) (step : ∀ i : Fin n, get l i.val = r*i.val) :
    Track n P f.testBit (fun i => r*i) := by
  have eq (i) (hi : i<n) : get l i = r*i := step ⟨i,hi⟩
  obtain ⟨hp,hb,inj,jump⟩ := certified h
  refine ⟨hp,fun i hi => by dsimp only;rw [← eq i hi];exact hb i hi,?_,?_⟩
  · intro t u ht hu e
    exact inj _ _ ht hu fun i hi => by rw [eq i hi];exact e i hi
  · intro t ht
    obtain ⟨i,hi,d,m⟩ := jump t ht
    rw [eq i hi] at d
    exact ⟨i,hi,d,fun j hj a => m j hj (by rw [eq j hj];exact a)⟩

theorem small15 : Grid 15 32730 := by
  refine ⟨2182,false,Reg15.f.testBit,by decide,by decide,regularData Reg15.certificate ?_,?_⟩
  · decide +kernel
  · intro t; simp

set_option maxRecDepth 100000
set_option exponentiation.threshold 300000
theorem small18 : Grid 18 262044 := by
  refine ⟨7279,true,Reg18.f.testBit,by decide,by decide,regularData Reg18.certificate ?_,?_⟩
  · decide +kernel
  · intro t
    have hf : Reg18.f >>> 262044 = 0 := by decide +kernel
    have mix : (sample 262044 Reg18.f 131022 ^^^ Reg18.f) &&& mask 262044 = mask 262044 := by decide +kernel
    have lt := Nat.mod_lt t (by decide : 0 < 262044)
    have b := congrArg (fun z : Nat => z.testBit (t%262044)) mix
    simp only [Nat.testBit_and,Nat.testBit_xor,bitmask,lt,decide_true,Bool.and_true,
      sample_ok hf (by decide : 131022<262044) (Nat.le_of_lt lt),Nat.mod_add_mod] at b
    change Reg18.f.testBit ((t+131022)%262044) = (Reg18.f.testBit (t%262044) ^^ true)
    revert b
    cases Reg18.f.testBit ((t+131022)%262044) <;> cases Reg18.f.testBit (t%262044) <;> decide

def Best (n P : Nat) := Grid n P ∧ ∀ p, Grid n p → p ≤ P
theorem regularOptima : Best 15 32730 ∧ Best 18 262044 :=
  ⟨⟨small15,fun _ => fifteen⟩,⟨small18,fun _ => eighteen⟩⟩
end Regular
#print axioms Regular.regularOptima


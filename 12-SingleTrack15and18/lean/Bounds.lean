import Sound
namespace Net
set_option maxHeartbeats 5000000
def sum (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => sum f n + f n
theorem total {f : Nat → Nat} {n k : Nat} (h : ∀ i, i<n → f i = k) :
 sum f n = n*k := by
 induction n with
 | zero => simp [sum]
 | succ n ih => rw [sum,ih (fun i hi => h i (by omega)),h n (by omega),Nat.succ_mul]
theorem add (f g : Nat → Nat) (n : Nat) :
 sum (fun i => f i + g i) n = sum f n + sum g n := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [sum,ih];omega
theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
 sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m := by
 induction n with
 | zero => simp only [sum];symm;simpa using total (n:=m) (k:=0) (f:=fun _ => 0) (by simp)
 | succ n ih => simp only [sum,ih,add]
theorem unique {f : Nat → Nat} {n : Nat} (hf : ∀ i, i<n → f i≤1)
 (hu : ∀ i j, i<n → j<n → f i=1 → f j=1 → i=j) : sum f n≤1 := by
 induction n with
 | zero => simp [sum]
 | succ n ih =>
   rw [sum]
   by_cases e : f n=1
   · have z : sum f n = n*0 := by
       apply total;intro i hi
       have := hu i n (by omega) (by omega)
       have := hf i (by omega)
       omega
     omega
   · have := ih (fun i hi => hf i (by omega)) (fun i j a b => hu i j (by omega) (by omega))
     have := hf n (by omega)
     omega
theorem positive {f : Nat → Nat} {n i : Nat} (hi : i<n) (h : f i=1) : 1≤sum f n := by
 induction n with
 | zero => omega
 | succ n ih =>
   rw [sum];by_cases i=n
   · subst i;omega
   · have := ih (by omega);omega
theorem one {f : Nat → Nat} {n i : Nat} (hi : i<n) (h : f i=1)
 (z : ∀ j, j<n → f j≤1) (u : ∀ j, j<n → f j=1 → j=i) : sum f n=1 :=
 Nat.le_antisymm (unique z (fun a b ha hb x y => (u a ha x).trans (u b hb y).symm)) (positive hi h)
theorem sumle {f : Nat → Nat} {n : Nat} (z : ∀ j, j<n → f j≤1) : sum f n≤n := by
 induction n with
 | zero => simp [sum]
 | succ n ih =>
   rw [sum]
   have := ih (fun j hj => z j (by omega))
   have := z n (by omega);omega

def enc (w : Nat → Bool) : Nat → Nat
| 0 => 0
| n+1 => 2*enc w n + (w n).toNat
theorem small (w : Nat → Bool) (n : Nat) : enc w n<2^n := by
 induction n with
 | zero => simp [enc]
 | succ n ih => rw [enc,Nat.pow_succ];cases w n <;> simp <;> omega
theorem agree (w v : Nat → Bool) (n : Nat) (h : enc w n=enc v n) :
 ∀ j, j<n → w j = v j := by
 induction n with
 | zero => intro j hj;omega
 | succ n ih =>
   rw [enc,enc] at h
   have g : enc w n=enc v n ∧ w n=v n := by
     cases a : w n <;> cases b : v n <;> simp [a,b] at h ⊢ <;> omega
   intro j hj
   by_cases e : j=n
   · exact e.symm ▸ g.2
   exact ih g.1 j (by omega)
theorem capacity {n P : Nat} (c : Attains n P) : P≤2^n := by
 obtain ⟨f,a,_,_,sep,_⟩ := c
 let w := fun t i => f ((t+a i)%P)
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

theorem translate (g : Nat → Nat) (n : Nat) :
 sum (fun t => g (t+1)) n + g 0 = sum g n + g n := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [sum];omega
theorem slide (g : Nat → Nat) (P : Nat) (h : ∀ t, g (t+P)=g t) (a : Nat) :
 sum (fun t => g (t+a)) P = sum g P := by
 induction a with
 | zero => rfl
 | succ a ih =>
   have b := translate (fun t => g (t+a)) P
   simp only [Nat.zero_add,show P+a=a+P by omega,h,ih,show ∀ t, t+1+a=t+a.succ by intros; omega] at b
   exact Nat.add_right_cancel b

def delta (f : Nat → Bool) (t : Nat) := (f t != f (t+1)).toNat
theorem parity (f : Nat → Bool) (t : Nat) :
 (sum (delta f) t+(f 0).toNat)%2 = (f t).toNat := by
 induction t with
 | zero => simp only [sum,Nat.zero_add]; cases f 0 <;> decide
 | succ t ih =>
   rw [sum,delta]
   cases a : f t <;> cases b : f (t+1) <;> simp [a] at ih ⊢ <;> omega
theorem divides {n P : Nat} (c : Attains n P) : (2*n) ∣ P := by
 obtain ⟨f,a,_,_,_,flip⟩ := c
 let F := fun t => f (t%P)
 have per (t) : F (t+P)=F t := by simp [F]
 have d (t) : delta F (t+P) = delta F t := by
   rw [delta,delta,per,show t+P+1=t+1+P by omega,per]
 let e := fun t i => delta F (t+a i)
 have eq (t i) : e t i=1 ↔ f ((t+a i)%P) ≠ f ((t+1+a i)%P) := by
   simp [e,delta,F,show t+a i+1=t+1+a i by omega]
 have u (t) (ht : t<P) : sum (e t) n=1 := by
   obtain ⟨i,hi,b,r⟩ := flip t ht
   apply one hi ((eq t i).mpr b) _ (fun j hj z => r j hj ((eq t j).mp z))
   intro j _;unfold e delta;cases (F (t+a j) != F (t+a j+1)) <;> decide
 have v (i) (_ : i<n) : sum (fun t => e t i) P=sum (delta F) P := slide _ _ d _
 have b := swap e P n
 rw [total u,total v,Nat.mul_one] at b
 have w := parity F P
 rw [show F P=F 0 by simpa using per 0] at w
 refine ⟨sum (delta F) P / 2,?_⟩
 refine b.trans ?_
 rw [Nat.mul_comm 2 n,Nat.mul_assoc]
 congr 1
 omega
end Net
#print axioms Net.divides
#print axioms Net.capacity

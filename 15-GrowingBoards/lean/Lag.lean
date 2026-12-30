import Register
import Partition

namespace Lag
/-- Reversible register sequences of alphabet size a and window length k. -/
structure Stream (k a : Nat) where
  w : Nat → Nat
  valid : ∀ j, w j < a
  recurs : ∀ j, w (j+k) = (w j+w (j+1))%a

variable {k a : Nat} (x y : Stream k a)

theorem cancel {u v w : Nat} (l : u<a) (r : v<a) (s : w<a)
    (h : (u+w)%a = (v+w)%a) : u=v := by
  have alt (z : Nat) (zh : z<a) :
      (z+w)%a = z+w ∨ (z+w)%a+a=z+w := by
    by_cases e : z+w<a
    · exact .inl (Nat.mod_eq_of_lt e)
    · right;rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have := alt u l
  have := alt v r
  omega

theorem forward (u t : Nat) (same : ∀ i, t≤i → i≤t+u → x.w i=y.w i) :
    x.w (t+u*k)=y.w (t+u*k) := by
  induction u generalizing t with
  | zero => simpa using same t (by omega) (by omega)
  | succ u ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,x.recurs,y.recurs,ih t (by intros;apply same <;>omega),
        show t+u*k+1=t+1+u*k by omega,ih (t+1) (by intros;apply same <;>omega)]

theorem high (u t : Nat) (same : ∀ i, t≤i → i<t+u → x.w i=y.w i)
    (endEq : x.w (t+u*k)=y.w (t+u*k)) : x.w (t+u)=y.w (t+u) := by
  induction u generalizing t with
  | zero => simpa using endEq
  | succ u ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,x.recurs,y.recurs,
        forward x y u t (by intros;apply same <;>omega),Nat.add_comm (y.w (t+u*k)),
        Nat.add_comm (y.w (t+u*k)) (y.w _)] at endEq
    have e := cancel (x.valid _) (y.valid _) (y.valid _) endEq
    rw [show t+u*k+1=t+1+u*k by omega] at e
    rw [show t+u.succ=t+1+u by omega]
    exact ih (t+1) (by intros;apply same <;>omega) e

theorem low (u t : Nat) (same : ∀ i, t<i → i≤t+u → x.w i=y.w i)
    (endEq : x.w (t+u*k)=y.w (t+u*k)) : x.w t=y.w t := by
  induction u generalizing t with
  | zero => simpa using endEq
  | succ u ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,x.recurs,y.recurs,show t+u*k+1=t+1+u*k by omega,
      forward x y u (t+1) (by intros;apply same <;>omega)] at endEq
    exact ih t (by intros;apply same <;>omega) (cancel (x.valid _) (y.valid _) (y.valid _) endEq)

def Collision (x : Stream k a) (d b : Nat) := ∀ j, j<b → x.w (j+d)=x.w j

theorem first (u r b : Nat) (nz : 0<r+u) (hx : Collision x (r+u*k) b)
    (hy : Collision y (r+u*k) b) (start : ∀ i, i<r+u → x.w i=y.w i) :
    ∀ i, i<r+u+b → x.w i=y.w i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro il
    by_cases e : i<r+u
    · exact start i e
    let j := i-(r+u)
    have h : j<b := by unfold j;omega
    have z : j+r+u=i := by unfold j;omega
    rw [←z]
    apply high
    · intros;apply ih <;>omega
    rw [Nat.add_assoc,hx j h,hy j h]
    exact ih j (by omega) (by omega)



def Both (x : Stream k a) (s d b : Nat) :=
  ∀ j, j<b → x.w (s+j+d)=x.w (s+j)

theorem second (u r b : Nat) (small : r<k) (bound : b+(u+1) ≤ k) (br : b≤r)
    (hx : Both x (k-r) (r+u*k) b) (hy : Both y (k-r) (r+u*k) b)
    (tail : ∀ i, b≤i → i<k → x.w i=y.w i) :
    ∀ i, i<k → x.w i=y.w i := by
  suffices q : ∀ n i, i<k → k-i≤n → x.w i=y.w i from fun i hi => q k i hi (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro i hi hn
    by_cases a : b≤i
    · exact tail i a hi
    apply low x y (u+1) i
    · intros;apply ih <;>omega
    rw [Nat.succ_mul,show i+(u*k+k)=k-r+i+(r+u*k) by omega,hx i (by omega),hy i (by omega)]
    exact ih _ (by omega) (by omega)

/-- Every collision between blocks at displacement r+uk can be encoded
by k-b letters. s chooses the origin and m is the beginning of the
erased interval. -/
theorem inject (u r b : Nat) (small : r<k) (nz : 0<r+u) (room : 2*b+u+1≤k) :
    ∃ s m : Nat, m+b≤k ∧
    ∀ x y : Stream k a, Both x s (r+u*k) b → Both y s (r+u*k) b →
      (∀ i, i<k-b → x.w (if i<m then i else i+b) = y.w (if i<m then i else i+b)) →
      ∀ i, i<k → x.w i=y.w i := by
  by_cases h : r+u+b≤k
  · refine ⟨0,r+u,h,?_⟩
    intro x y hx hy eq i hi
    simp only [Both,Nat.zero_add] at hx hy
    have t : ∀ j, j<r+u → x.w j=y.w j := fun j hj => by simpa [hj] using eq j (by omega)
    by_cases l : i<r+u+b
    · exact first x y u r b nz hx hy t _ l
    have e := eq (i-b) (by omega)
    rw [if_neg (by omega),Nat.sub_add_cancel (by omega)] at e
    exact e
  · refine ⟨k-r,0,by omega,?_⟩
    intro x y hx hy eq
    apply second x y u r b small (by omega) (by omega) hx hy
    intro i lo hi
    simpa [Nat.sub_add_cancel lo] using eq (i-b) (by omega)

def code (a : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => code a v n*a + v n

theorem bounded (a : Nat) (v : Nat → Nat) (valid : ∀ i, v i<a) (n : Nat) :
    code a v n < a^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.mul_le_mul_right a (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at h
    rw [code,Nat.pow_succ]
    have := valid n
    omega

theorem recover (v w : Nat → Nat) (hv : ∀ i, v i<a) (hw : ∀ i, w i<a) (n : Nat)
    (h : code a v n = code a w n) : ∀ i, i<n → v i=w i := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [code,code] at h
    have e := congrArg (fun z => z%a) h
    dsimp only at e
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hv n),Nat.mod_eq_of_lt (hw n)] at e
    intro i hi
    by_cases f : i=n
    · exact f.symm ▸ e
    exact ih (Nat.eq_of_mul_eq_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) (hv n))
      (by omega)) _ (by omega)


theorem sameFuture (hk : 2≤k) (h : ∀ i, i<k → x.w i=y.w i) (i : Nat) : x.w i=y.w i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<k
    · exact h i l
    rw [←Nat.sub_add_cancel (by omega : k≤i),x.recurs,y.recurs,ih (i-k) (by omega),
      ih (i-k+1) (by omega)]

/-- Count distinct colliding k-words, without a field assumption.
Each stream is read starting at the origin s obtained in inject. -/
theorem count (k a u r b : Nat) (hk : 2≤k) (small : r<k) (nz : 0<r+u)
    (room : 2*b+u+1≤k) :
    ∃ s, ∀ L : List (Stream k a), (∀ v ∈ L, Both v s (r+u*k) b) →
      (L.map (fun v => fun i : Fin k => v.w (s+i.val))).Nodup →
      L.length ≤ a^(k-b) := by
  obtain ⟨s,m,_,g⟩ := inject (a:=a) u r b small nz room
  refine ⟨s,?_⟩
  intro L hits nd
  let v := fun (z : Stream k a) i => z.w (if i<m then i else i+b)
  let f := fun z => code a (v z) (k-b)
  have h (z) (i) : v z i<a := (z.valid _)
  have d : (L.map f).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map] at nd ⊢
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne e
    have eq := recover (v x) (v y) (h x) (h y) _ e
    exact ne (funext fun i => sameFuture x y hk (g x y (hits x hx) (hits y hy) eq) _)
  have p := SparseGraph.small _ (List.range (a^(k-b))) d (by
    intro i hi
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (bounded a (v z) (h z) _))
  simpa using p

open Coverage
def run (a n : Nat) (x : Seed n) (h : Valid a x) : Stream (n+2) a where
  w j := iter a n x j 0
  valid j := validIter h j 0
  recurs j := by
    rw [show j+(n+2)=j+1+(n+1) by omega,read a n x (j+1) (n+1) (by omega),read a n x j 1 (by omega),iter]
    simp [Coverage.forward]

/-- Any seed can be read at the chosen origin. -/
theorem represent (a n s : Nat) (y : Seed n) (hy : Valid a y) :
    ∃ x : Stream (n+2) a, ∀ i : Fin (n+2), x.w (s+i.val)=y i := by
  obtain ⟨z,hz,e⟩ := prior a n y hy s
  refine ⟨run a n z hz,fun i => ?_⟩
  change iter a n z (s+i.val) 0 = y i
  rw [read _ _ _ _ _ i.isLt,e]
end Lag
#print axioms Lag.count
#print axioms Lag.represent

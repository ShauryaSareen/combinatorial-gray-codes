import Rigidity
namespace Tracks
variable {n P d p : Nat}

theorem compress {A : Type} (f : Nat → A) (n : Nat) :
    ∃ (m : Nat) (r : Nat → Nat), Onto n m r ∧
      (∀ i, i<n → r i<m) ∧ (∀ i j, i<n → j<n → (r i=r j ↔ f i=f j)) := by
  classical
  induction n with
  | zero => exact ⟨0,id,by simp [Onto],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨m,r,onR,lt,eq⟩ := ih
    suffices ∃ k b, (∀ i, i<n → (r i=k ↔ f i=f n)) ∧ k<b ∧ m≤b ∧
        (∀ j, m≤j → j<b → j=k) by
      obtain ⟨k,b,h,hk,hb,last⟩ := this
      refine ⟨b,fun i => if i=n then k else r i,?_,?_,?_⟩
      · intro j hj
        by_cases l : j<m
        · obtain ⟨i,hi,e⟩ := onR j l
          exact ⟨i,by omega, by simp [Nat.ne_of_lt hi,e]⟩
        exact ⟨n,by omega, by simp [last j (by omega) hj]⟩
      · intro i hi; dsimp only; split
        · exact hk
        exact Nat.lt_of_lt_of_le (lt i (by omega)) hb
      · intro i j hi hj
        by_cases a : i=n <;> by_cases b : j=n
        · simp [a,b]
        · simp only [a,if_true, eq_self,if_neg b]; rw [eq_comm,h j (by omega),eq_comm]
        · simp only [b,if_true, eq_self,if_neg a]; exact h i (by omega)
        · simp only [if_neg a,if_neg b]; exact eq i j (by omega) (by omega)
    by_cases H : ∃ i, i<n ∧ f i=f n
    · obtain ⟨i,hi,e⟩ := H
      exact ⟨r i,m,fun j hj => by rw [eq j i hj hi,e],lt i hi,by omega,by intros;omega⟩
    exact ⟨m,m+1,fun i hi => iff_of_false (Nat.ne_of_lt (lt i hi))
      (fun e => H ⟨i,hi,e⟩),by omega,by omega,by intros;omega⟩

def tag (C : Code n P) (d i t : Nat) : Prop :=
  ∃ k, change C.f (t+k*d+C.a i)=true

theorem tag_shift (C : Code n P) (e : p*d=P) (pp : 0<p)
    {π : Nat → Nat} (h : Translation C d π) (i : Nat) (hi : i<n) :
    tag C d (π i) = tag C d i := by
  funext t
  apply propext
  constructor
  · rintro ⟨k,g⟩
    exact ⟨k+1,by rw [Nat.succ_mul,←Nat.add_assoc,Nat.add_assoc (t+k*d), h i hi];exact g⟩
  rintro ⟨k,g⟩
  have l : (k+p-1).succ=k+p := by omega
  refine ⟨k+p-1,?_⟩
  rw [← h i hi,←Nat.add_assoc,Nat.add_assoc t,←Nat.succ_mul,l,Nat.add_mul,e]
  unfold change
  rw [show t+(k*d+P)+C.a i=t+k*d+C.a i+P by omega,
    show t+k*d+C.a i+P+1=t+k*d+C.a i+1+P by omega,C.per,C.per]
  exact g

theorem tag_size (C : Code n P) (e : p*d=P) {r : Nat → Nat} {m : Nat}
    (onR : Onto n m r) (lt : ∀ i, i<n → r i<m)
    (eq : ∀ i j, i<n → j<n → (r i=r j ↔ tag C d i=tag C d j)) :
    n ≤ m*p := by
  have one (t) : ∃ i, i<n ∧ change C.f (t+C.a i)=true ∧
      ∀ j, j<n → change C.f (t+C.a j)=true → i=j := by
    simpa only [shiftedChange] using C.one t
  let u := fun t => Classical.choose (one t)
  have pick (j) : ∃ t, j<m → ∀ i, i<n → r i=j → tag C d i t := by
    by_cases hj : j<m
    · obtain ⟨x,hx,hj'⟩ := onR j hj
      obtain ⟨t,g⟩ := someChange C x
      refine ⟨t,fun _ i hi a => ?_⟩
      rw [((eq i x hi hx).mp (a.trans hj'.symm))]
      exact ⟨0,by simpa⟩
    exact ⟨0,fun a => False.elim (hj a)⟩
  let T := fun j => Classical.choose (pick j)
  let l := (List.range m).flatMap fun j => (List.range p).map fun k => u (T j+k*d)
  have cover : ∀ i, i ∈ List.range n → i ∈ l := by
    intro i a
    have hi := List.mem_range.mp a
    obtain ⟨k,hk⟩ := Classical.choose_spec (pick (r i)) (lt i hi) i hi rfl
    apply List.mem_flatMap.mpr
    refine ⟨r i,List.mem_range.mpr (lt i hi),List.mem_map.mpr ⟨k%p,List.mem_range.mpr
      (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (e.symm ▸ C.pos : 0<p*d))),?_⟩⟩
    apply (Classical.choose_spec (one _)).2.2 i hi
    have w (b) : C.f (T (r i)+k%p*d+b) = C.f (T (r i)+k*d+b) := by
      apply same_phase C
      apply Nat.mod_eq_mod_iff.mpr
      refine ⟨k/p,0,?_⟩
      have v := congrArg (fun x => x*d) (Nat.mod_add_div k p)
      dsimp at v
      rw [Nat.add_mul,Nat.mul_comm p (k/p),Nat.mul_assoc, e] at v
      omega
    unfold change
    rw [Nat.add_assoc _ (C.a i) 1,w,w,←Nat.add_assoc _ (C.a i) 1]
    exact hk
  simpa [l,List.length_flatMap,List.map_const',List.sum_replicate_nat] using
    count_subset List.nodup_range cover

def total (f : Signal) : Nat → Bool
  | 0 => false
  | k+1 => total f k ^^ f k

theorem total_rotate (f : Signal) (k : Nat) :
    (total (fun i => f (i+1)) k ^^ f 0) = (total f k ^^ f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,Bool.xor_right_comm,ih,total]

theorem total_sign (f : Signal) (z : Bool) (k : Nat) :
    total (fun i => f i ^^ z) k = (total f k ^^ (if k%2=1 then z else false)) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,total]
    rcases (show k%2=1 ∨ k%2=0 by omega) with a|a
    · rw [if_pos a,if_neg (by omega)]
      cases z <;> cases f k <;> cases total f k <;> decide
    · rw [if_neg (by omega),if_pos (by omega)]
      simp

theorem oddSymmetryBound (C : Code n P) (e : p*d=P) (po : p%2=1) (pl : 1<p)
    {π : Nat → Nat} (h : Translation C d π) (hp : ∀ i, i<n → π i<n) :
    P + 2^(n/p) ≤ 2^n := by
  obtain ⟨m,r,onR,lt,eq⟩ := compress (tag C d) n
  have a := tag_size C e onR lt eq
  have ml : n/p ≤ m := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self n p) a) (by omega)
  obtain ⟨z,hz⟩ := (signed_iff C d π).mp h
  have dp : 0<d := Nat.pos_of_mul_pos_left (e.symm ▸ C.pos : 0<p*d)
  have dl : d<P := by
    have t := Nat.mul_lt_mul_of_pos_right pl dp
    rw [Nat.one_mul,e] at t;exact t
  let F := fun i k => C.f (k*d+C.a i)
  have sign : ∀ i, i<n → (total (F (π i)) p ^^ z i) = total (F i) p := by
    intro i hi
    have s : (fun k => F i (k+1)) = (fun k => F (π i) k ^^ z i) := by
      funext k; unfold F;rw [Nat.succ_mul,hz i hi]
    have cy : F i p = F i 0 := by
      unfold F; rw [e,Nat.add_comm P,C.per,Nat.zero_mul,Nat.zero_add]
    have u := total_rotate (F i) p
    rw [s,total_sign,if_pos po,cy] at u
    cases g : F i 0 <;> simp [g] at u <;> exact u
  have b := blockBound (s:=fun i => total (F i) p) hz
    (fun he => Nat.not_le_of_gt dl (Nat.le_of_dvd dp he)) hp onR
    (fun i hi => (eq _ _ (hp i hi) hi).mpr (tag_shift C e (by omega) h i hi)) sign
  exact Nat.le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) ml) P) b
end Tracks
#print axioms Tracks.oddSymmetryBound

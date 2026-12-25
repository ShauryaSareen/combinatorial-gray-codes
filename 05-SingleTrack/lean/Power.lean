import Count
import OrbitBound
namespace Gray06E
open Gray06D
variable {n x p k m : Nat}

theorem gcd_fix (hn : 1<n) (x i j : Nat) (a : rot n i x=x) (b : rot n j x=x) :
    rot n (Nat.gcd i j) x=x := by
  let A := cyclic_ring hn
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    by_cases z : i=0
    · subst i; simpa
    have mult (l : Nat) : rot n (i*l) x=x := by
      induction l with
      | zero => rw [Nat.mul_zero,A.id]
      | succ l h => rw [Nat.mul_succ,← A.mul,a,h]
    have r : rot n (j%i) x=x := by
      have e := b
      conv at e => lhs; arg 2; rw [← Nat.mod_add_div j i]
      rw [← A.mul,mult] at e
      exact e
    rw [Nat.gcd_rec]
    exact ih (j%i) (Nat.mod_lt _ (by omega)) i r a

def PrimeDiv (p : Nat) := 1<p ∧ ∀ i, i∣p → i=1 ∨ i=p

theorem proper_factor (hp : PrimeDiv p) {a b : Nat}
    (e : a*b=p^k*p) (lt : a<p^k*p) : a ∣ p^k := by
  have pb : p ∣ b := by
    rcases hp.2 _ (Nat.gcd_dvd_right b p) with u|u
    · have cp : Nat.Coprime b p := u
      have bd : b ∣ p^(k+1) := ⟨a,by rw [Nat.pow_succ,←e,Nat.mul_comm]⟩
      have eq := (cp.pow_right (k+1)).gcd_eq_one
      rw [Nat.gcd_eq_left bd] at eq
      rw [eq,Nat.mul_one] at e;omega
    · exact u ▸ Nat.gcd_dvd_left b p
  obtain ⟨v,hv⟩ := pb
  rw [hv,Nat.mul_comm p v,←Nat.mul_assoc] at e
  exact ⟨v,(Nat.eq_of_mul_eq_mul_right (by have := hp.1;omega) e).symm⟩

theorem nonfree_fix (hn : 1<n) (hp : PrimeDiv p) (en : n=p^k*p)
    (hx : x<2^n) (h : free (ring n) x ≠ true) : rot n (p^k) x=x := by
  let A := cyclic_ring hn
  have g := A.free_test (x:=x) (by simpa [ring,Nat.one_shiftLeft])
  rw [Ne,g] at h
  simp only [ring,Classical.not_forall] at h
  obtain ⟨i,hi,e,ne⟩ := h
  have le := Nat.le_of_dvd (by omega : 0<i) (Nat.gcd_dvd_left i n)
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right i n
  obtain ⟨l,hl⟩ := proper_factor hp (hv.symm.trans en) (by omega)
  have u := gcd_fix hn x i n e (A.full x)
  rw [hl]
  clear hl
  induction l with
  | zero => rw [Nat.mul_zero,A.id]
  | succ l ih => rw [Nat.mul_succ,←A.mul,u,ih]

theorem repeated (hn : 0<n) (hm : 0<m) (h : rot n m x=x)
    (j : Nat) (hj : j<n) : x.testBit j = x.testBit (j%m) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases jj : j<m
    · rw [Nat.mod_eq_of_lt jj]
    have d := rot_bit hn m x (j-m)
    rw [h,dst,if_pos (by omega),Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt hj] at d
    rw [d,Nat.mod_eq_sub_mod (by omega : j≥m)]
    exact ih _ (by omega) (by omega)

theorem low_eq {y : Nat} (hx : x<2^n) (hy : y<2^n)
    (h : ∀ j, j<n → x.testBit j=y.testBit j) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<n
  · exact h i g
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show n≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx u),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy u)]

theorem binary (f : Nat → Bool) (n : Nat) :
    ∃ x, x<2^n ∧ ∀ j, j<n → x.testBit j=f j := by
  induction n with
  | zero => exact ⟨0,by decide,by intros;omega⟩
  | succ n ih =>
    obtain ⟨x,h,e⟩ := ih
    refine ⟨(x ||| (f n).toNat <<< n)%2^(n+1),Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
    intro j hj
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases a : j<n
    · simp [e j a,show ¬ j≥n by omega]
    have t : j=n := by omega
    rw [t,Nat.testBit_lt_two_pow h]
    cases f n <;> simp

theorem repeats_exist (hn : 1<n) (hm : 0<m) (ml : m<n) (md : m ∣ n)
    (a : Nat) (ha : a<2^m) :
    ∃ x, x<2^n ∧ free (ring n) x ≠ true ∧ x%2^m=a := by
  obtain ⟨x,hx,bit⟩ := binary (fun i => a.testBit (i%m)) n
  have fix : rot n m x=x := by
    have rb := (cyclic_ring hn).preserve m x (by simpa [ring,Nat.one_shiftLeft])
    apply low_eq (n:=n) (by simpa [ring,Nat.one_shiftLeft] using rb) hx
    intro j hj
    let i := (j+(n-m))%n
    have i0 : i<n := Nat.mod_lt _ (by omega)
    have dstj : dst n m i=j := by
      unfold dst i
      rw [if_pos i0,Nat.mod_add_mod,Nat.add_assoc,Nat.sub_add_cancel (by omega),
        Nat.add_mod_right,Nat.mod_eq_of_lt hj]
    have b := rot_bit (by omega : 0<n) m x i
    rw [dstj] at b
    rw [b,bit _ i0,bit j hj]
    have d : i%m=j%m := by
      unfold i
      rw [Nat.mod_mod_of_dvd _ md]
      have e := Nat.mod_eq_sub_mod (by omega : n≥m)
      rw [←Nat.add_mod_mod,←e,Nat.mod_eq_zero_of_dvd md,Nat.add_zero]
    rw [d]
  refine ⟨x,hx,?_,?_⟩
  · intro h
    have t := ((cyclic_ring hn).free_test (x:=x) (by simpa [ring,Nat.one_shiftLeft])).mp h m ml fix
    omega
  apply low_eq (Nat.mod_lt _ (Nat.pow_pos (by decide))) ha
  intro j hj
  rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,bit _ (by omega),Nat.mod_eq_of_lt hj]

theorem splitLength (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length + (l.filter (fun i => !(f i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [e] <;> omega

theorem primePowerCount (hn : 1<n) (hp : PrimeDiv p) (en : n=p^k*p) :
    F n + 2^(p^k) = 2^n := by
  have hm := Nat.pow_pos (show 0<p by have := hp.1;omega) (n:=k)
  have ml : p^k<n := by
    have u := Nat.mul_lt_mul_of_pos_left hp.1 hm
    rw [Nat.mul_one] at u;omega
  let B := (List.range (2^n)).filter (fun x => !(free (ring n) x))
  let low := fun x : Nat => x%2^(p^k)
  have mem (x) : x ∈ B ↔ x<2^n ∧ free (ring n) x ≠ true := by simp [B]
  have nd : (B.map low).Nodup := by
    apply Tracks.map_nodup (List.nodup_range.sublist List.filter_sublist)
    intro a ha b hb eq
    obtain ⟨ua,va⟩ := (mem a).mp ha
    obtain ⟨ub,vb⟩ := (mem b).mp hb
    apply low_eq ua ub
    intro j hj
    rw [repeated (by omega : 0<n) hm (nonfree_fix hn hp en ua va) j hj,
        repeated (by omega : 0<n) hm (nonfree_fix hn hp en ub vb) j hj]
    have s := congrArg (fun t : Nat => t.testBit (j%(p^k))) eq
    simpa [low,Nat.testBit_mod_two_pow,Nat.mod_lt j hm] using s
  have lo := count_bound nd (R:=List.range (2^(p^k))) (by
    intro x h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  have hi := count_bound (List.nodup_range (n:=2^(p^k))) (R:=B.map low) (by
    intro a ha
    obtain ⟨x,h,v,e⟩ := repeats_exist hn hm ml ⟨p,en⟩ a (List.mem_range.mp ha)
    exact List.mem_map.mpr ⟨x,(mem x).mpr ⟨h,v⟩,e⟩)
  have eq := Nat.le_antisymm lo hi
  rw [List.length_map,List.length_range] at eq
  have t := splitLength (List.range (2^n)) (free (ring n))
  rw [List.length_range] at t
  rw [←eq]
  simpa only [F,freeList,ring,Nat.one_shiftLeft,B] using t

theorem primePowerLift (hn : 1<n) (hp : PrimeDiv p) (en : n=p^k*p)
    {u : Nat} (hu : u<n) (unit : Nat.Coprime u n) {P : List Nat}
    (perm : P.Perm (representatives (ring n) (free (ring n)))) (ne : P≠[])
    (lift : Lift (ring n) P u) :
    ∃ B, let R := develop (track (rot n) u) B n
         RawCycle (FreeWord (ring n)) R ∧ SingleTrack n R ∧ R.length + 2^(p^k) = 2^n := by
  obtain ⟨B,h,t,e⟩ := optimal_at_unit hn hu unit perm ne lift
  exact ⟨B,h,t,by rw [e];exact primePowerCount hn hp en⟩

-- The exact cyclic-tiling input, stated independently of codes or their optimality.
def ReducedSands (p k : Nat) : Prop :=
  ∀ (P : Nat) (a : Nat → Nat) (b : Nat → Bool), 0<P → p ∣ P →
    (∀ t, b (t+P) = b t) →
    (∀ d, (∀ t, b (t+d)=b t) → P ∣ 2*d) →
    (∀ t, ∃ i, i<p^k*p ∧ b (t+a i)=true ∧
      ∀ j, j<p^k*p → b (t+a j)=true → i=j) →
    ∀ i, i<p^k*p → ∃ j, j<p^k*p ∧
      ∀ t, b (t+(P/p+a i))=b (t+a j)

theorem primePowerUpper (hp : PrimeDiv p) (po : p%2=1)
    (sands : ReducedSands p k) {P : Nat} (C : Tracks.Code (p^k*p) P) :
    P + 2^(p^k) ≤ 2^(p^k*p) := by
  have dv : p ∣ P := Nat.dvd_trans (Nat.dvd_mul_left p (p^k))
    (Nat.dvd_trans (Nat.dvd_mul_left _ 2) (Tracks.periodDiv C))
  have b := sands P C.a (Tracks.change C.f) C.pos dv (by
    intro t; unfold Tracks.change
    rw [show t+P+1=t+1+P by omega,C.per,C.per]) (by
    intro d hd
    rcases Tracks.transitionPeriod C d hd with x|x
    · exact Nat.dvd_trans x.1 (Nat.dvd_mul_left _ 2)
    exact x.1) (by intro t; simpa only [Tracks.shiftedChange] using C.one t)
  let π := fun i => if hi : i<p^k*p then Classical.choose (b i hi) else 0
  have tr : Tracks.Translation C (P/p) π := by
    intro i hi
    simp only [π,dif_pos hi]
    exact (Classical.choose_spec (b i hi)).2
  have a := Tracks.oddSymmetryBound C (Nat.mul_div_cancel' dv) po hp.1 tr (by
    intro i hi; simp only [π,dif_pos hi]; exact (Classical.choose_spec (b i hi)).1)
  rwa [Nat.mul_div_cancel _ (by have := hp.1;omega : 0<p)] at a
end Gray06E
#print axioms Gray06E.primePowerUpper
#print axioms Gray06E.primePowerCount
#print axioms Gray06E.primePowerLift

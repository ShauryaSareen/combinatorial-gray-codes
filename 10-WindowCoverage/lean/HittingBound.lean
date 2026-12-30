import Greedy
namespace Line.Sample
open Finite

theorem collision {q b N : Nat} {D : List W} (hq : 2 ≤ q)
    (nd : D.Nodup) (val : ∀ w ∈ D, words q (N+b) w)
    (i j : Nat) (lt : i<j) (hj : j ≤ N) :
    cnt D (fun w => factor b w i=factor b w j) ≤ q^N := by
  obtain ⟨A,_,l,h⟩ := (allWords q N (by omega)).2
  let f := fun w : W => w.take j ++ w.drop (j+b)
  let L := keep D (fun w => factor b w i=factor b w j)
  have u : (L.map f).Nodup := by
    apply image_nd (distinct nd _)
    intro w hw v hv e
    obtain ⟨a,bw⟩ := (kept _ _ _).mp hw
    obtain ⟨c,bv⟩ := (kept _ _ _).mp hv
    have eq : (w.take j).length=(v.take j).length := by
      simp [(val w a).1,(val v c).1]
    obtain ⟨g,r⟩ := List.append_inj e eq
    exact reconstruct b i j w v lt bw bv g r
  have a : (L.map f).length ≤ A.length := by
    apply le_of_subset u
    intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    obtain ⟨e,v⟩ := val _ ((kept _ _ _).mp hw).1
    exact (h _).mpr ⟨by simp [f,e];omega,(valid_append _ _ _).mpr
      ⟨(Gap.parts v).1,(Gap.parts v).2⟩⟩
  rw [List.length_map,l] at a
  exact a

theorem repeats {q b N : Nat} {D : List W} (hq : 2 ≤ q)
    (nd : D.Nodup) (val : ∀ w ∈ D, words q (N+b) w) :
    cnt D (fun w => ¬UniqueFactors b N w) ≤ (N+1)*((N+1)*q^N) := by
  classical
  let F := fun i j w => i<j ∧ factor b w i=factor b w j
  let A := List.range (N+1)
  have e : A.length=N+1 := List.length_range
  apply Nat.le_trans (sum_union A D (fun i w => ∃ j ∈ A, F i j w) _ ?_)
  · rw [←e] -- rewrite both factors
    apply sum_le
    intro i _
    apply Nat.le_trans (sum_union A D (F i) _ (fun _ _ h => h))
    apply sum_le
    intro j hj
    by_cases h : i<j
    · have lt := List.mem_range.mp hj
      exact Nat.le_trans (mono (fun _ _ t => t.2)) (collision hq nd val i j h (by omega))
    · have z : keep D (F i j)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        simp [F,h]
      simp [cnt,z]
  · intro w _ u
    unfold UniqueFactors at u
    apply Classical.byContradiction
    intro f
    apply u
    intro i a j d g
    by_cases l : i<j
    · exact (f ⟨i,List.mem_range.mpr (by omega),j,List.mem_range.mpr (by omega),l,g⟩).elim
    by_cases r : j<i
    · exact (f ⟨j,List.mem_range.mpr (by omega),i,List.mem_range.mpr (by omega),r,g.symm⟩).elim
    omega

theorem finiteHit (q b N r : Nat) (hq : 2 ≤ q) :
    ∃ U : List W, U.Nodup ∧ (∀ u ∈ U, words q (N+b) u) ∧ Gap.Hits q r (N+b) U ∧
    (N+1)*U.length ≤ (N/(r+1)+2)*q^(N+b) + (N+1)^3*q^N := by
  obtain ⟨D,nd,l,mem⟩ := (allWords q (N+b) (by omega)).2
  obtain ⟨A,na,_,am⟩ := (allWords q b (by omega)).2
  let V := keep D (UniqueFactors b N)
  have good (w : W) (hw : w ∈ V) (i : Nat) (hi : i≤N) : factor b w i ∈ A := by
    obtain ⟨e,a⟩ := (mem w).mp ((kept _ _ _).mp hw).1
    exact (am _).mpr ⟨by simp [factor,e];omega,(Gap.parts (Gap.parts a).2).1⟩
  obtain ⟨key,g⟩ := greedy r V A na good (fun _ h => ((kept _ _ _).mp h).2)
  let P := selected b N r key
  refine ⟨keep D P,distinct nd _,fun w h => (mem _).mp ((kept _ _ _).mp h).1,
    hits _ _ _ _ key _ (fun w h e => (kept _ _ _).mpr ⟨(mem _).mpr h,e⟩),?_⟩
  have count : cnt D P ≤ cnt V P + cnt D (fun w => ¬UniqueFactors b N w) := by
    unfold V
    rw [reduce]
    apply union
    intro w _ a
    by_cases h : UniqueFactors b N w
    · exact .inl ⟨h,a⟩
    · exact .inr h
  have x : V.length ≤ q^(N+b) := by
    have := Finite.split D (UniqueFactors b N)
    change cnt D _ ≤ _
    omega
  have r1 := Nat.le_trans g (Nat.mul_le_mul_left _ x)
  have r2 := Nat.mul_le_mul_left (N+1) (repeats (b:=b) (N:=N) hq nd (fun w => (mem w).mp))
  apply Nat.le_trans (Nat.mul_le_mul_left _ count)
  rw [Nat.mul_add (N+1),show (N+1)^3*q^N = (N+1)*((N+1)*((N+1)*q^N)) by grind]
  exact Nat.add_le_add r1 r2

/-- Lemma 10 with integer constants. For all t >= 64 take N=floor(t/2).
The density is at most 1/(r+1) + 6/t. -/
theorem lemma10 (q r t : Nat) (hq : 2 ≤ q) (ht : 64 ≤ t) :
    ∃ U : List W, U.Nodup ∧ (∀ u ∈ U, words q t u) ∧ Gap.Hits q r t U ∧
      (r+1)*t*U.length ≤ (t+6*(r+1))*q^t := by
  let N := t/2
  let b := t-N
  have ne : 32 ≤ N := by unfold N;omega
  have be : N ≤ b := by unfold b N;omega
  have te : t=N+b := by unfold b N;omega
  have big : (N+1)^3 ≤ 2^N := by
    obtain ⟨i,e⟩ : ∃ i, N=i+32 := ⟨N-32,by omega⟩
    rw [e]
    clear e
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i.succ+32=i+32+1 by omega,Nat.pow_succ 2]
      have a := Nat.pow_le_pow_left (show 8*(i+32+1+1) ≤ 9*(i+32+1) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at a
      omega
  have a : (N+1)^3 * q^N ≤ q^t := by
    rw [te,Nat.add_comm N b,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans big (Nat.le_trans
      (Nat.pow_le_pow_left hq N) (Nat.pow_le_pow_right (by omega) be)))
  obtain ⟨U,d,v,h,f⟩ := finiteHit q b N r hq
  rw [← te] at v h f
  refine ⟨U,d,v,h,?_⟩
  have c := Nat.mul_le_mul_left (2*(r+1)) (Nat.le_trans f (Nat.add_le_add_left a _))
  have j := Nat.mul_le_mul_right (q^t) (show 2*(r+1)*(N/(r+1)) ≤ t by
    have := Nat.div_mul_le_self N (r+1)
    rw [Nat.mul_comm (N/(r+1))] at this
    unfold N at *
    rw [Nat.mul_assoc]
    omega)
  have y := Nat.mul_le_mul_right ((r+1)*U.length) (show t ≤ 2*(N+1) by unfold N;omega)
  grind
end Line.Sample
#print axioms Line.Sample.lemma10

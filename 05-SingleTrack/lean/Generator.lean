import Decomposition
namespace Gray06E
open Gray06D

def part (B : List Nat) (n u j a q : Nat) :=
  (List.range q).flatMap fun i =>
    B.map (fun x => (rot n (u*(a+i)) x).testBit j)

theorem split_part {a q n : Nat} (eq : a+q=n) (B : List Nat) (u j : Nat) :
    column (develop (track (rot n) u) B n) j = part B n u j 0 a ++ part B n u j a q := by
  simp only [column,develop,List.map_flatMap,List.map_map,Function.comp_def,track]
  rw [← eq,List.range_add,List.flatMap_append,List.flatMap_map]
  simp [part]

theorem read_shift {n u k j : Nat} (hn : 1 < n) (h : (u*k)%n=j) (i x) :
    (rot n (u*(k+i)) x).testBit j = (rot n (u*i) x).testBit 0 := by
  have e : dst n (u*k) 0 = j := by simp [dst,show 0<n by omega,h]
  rw [Nat.mul_add,← (cyclic_ring hn).mul,← e,rot_bit (by omega)]

theorem generatorColumns {n u : Nat} (hn : 1 < n) (unit : Nat.Coprime u n) (B) :
    SingleTrack n (develop (track (rot n) u) B n) := by
  intro j hj
  obtain ⟨k,hk,e⟩ := mod_mul_surj unit hj
  refine ⟨part B n u 0 0 (n-k),part B n u 0 (n-k) k,split_part (by omega) B u 0,?_⟩
  rw [split_part (a:=k) (q:=n-k) (by omega)]
  congr 1
  · unfold part
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    apply List.map_congr_left
    intro x _
    simp only [Nat.zero_add]
    have a := read_shift hn e (n-k+i) x
    rw [show k+(n-k+i)=n+i by omega,Nat.mul_add, Nat.mul_comm u n,
      ← (cyclic_ring hn).mul, Nat.mul_comm n u] at a
    have t : rot n (u*n) (rot n (u*i) x) = rot n (u*i) x :=
      complete_turn (cyclic_ring hn) (Nat.dvd_mul_left n u) _
    rw [t] at a
    exact a
  · unfold part
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    apply List.map_congr_left
    intro x _
    simp only [Nat.zero_add]
    exact read_shift hn e i x

theorem generatorCode {n u : Nat} (hn : 1 < n) (hu : u < n)
    (unit : Nat.Coprime u n) {P : List Nat}
    (perm : P.Perm (representatives (ring n) (free (ring n)))) (nonempty : P ≠ [])
    (lift : Lift (ring n) P u) :
    ∃ B, B.length = P.length ∧
      RawCycle (FreeWord (ring n)) (develop (track (rot n) u) B n) ∧
      SingleTrack n (develop (track (rot n) u) B n) := by
  obtain ⟨B,lb,cycles,_,cover⟩ := ringDecomposition hn hu perm nonempty lift
  rw [show u.gcd n=1 from unit,Nat.div_one] at cycles cover
  obtain ⟨_,ne,nd,w⟩ := cycles 0 (by decide)
  have e : component (rot n) B u n 0 = develop (track (rot n) u) B n := by
    unfold component
    simpa using List.map_congr_left (l:=develop (track (rot n) u) B n)
      (f:=rot n 0) (g:=id) (fun x _ => (cyclic_ring hn).id x)
  rw [e] at ne nd w
  refine ⟨B,lb,⟨ne,nd,?_,w⟩,generatorColumns hn unit B⟩
  intro x
  rw [cover]
  constructor
  · intro hx
    exact ⟨0,by decide,by rw [e];exact hx⟩
  · rintro ⟨c,hc,hx⟩
    rw [show c=0 by omega,e] at hx
    exact hx
end Gray06E

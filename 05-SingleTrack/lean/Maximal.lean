import Generator
namespace Gray06E
open Gray06D

/-- Exact finite full-period word count, defined by enumeration. -/
def F (n : Nat) := (freeList (ring n)).length

theorem mem_free {x n} : x ∈ freeList (ring n) ↔ FreeWord (ring n) x := by
  simp [freeList,FreeWord]

theorem no_return {n u : Nat} {B : List Nat}
    (nd : (develop (track (rot n) u) B n).Nodup)
    {x} (hx : x ∈ B) {i} (hi : i < n) (ne : i ≠ 0)
    (hn : 1 < n) : rot n (u*i) x ≠ x := by
  have h := (List.pairwise_flatMap.mp (show List.Pairwise (· ≠ ·)
    ((List.range n).flatMap fun k => B.map (track (rot n) u k)) from nd)).2
  have e := List.pairwise_iff_getElem.mp h 0 i (by simp;omega) (by simpa) (by omega)
  rw [List.getElem_range,List.getElem_range] at e
  intro eq
  have p : x ∈ B.map (track (rot n) u 0) := by
    apply List.mem_map.mpr
    exact ⟨x,hx,by rw [track,Nat.mul_zero,(cyclic_ring hn).id]⟩
  exact e x p x (List.mem_map.mpr ⟨x,hx,eq⟩) rfl

theorem stride_unit {n u : Nat} {B : List Nat} (hn : 1 < n)
    (hb : B ≠ []) (nd : (develop (track (rot n) u) B n).Nodup) :
    Nat.Coprime u n := by
  have hp : 0 < n := by omega
  have hd := Nat.gcd_pos_of_pos_right u hp
  have eq := Nat.mul_div_cancel' (Nat.gcd_dvd_right u n)
  by_cases h : Nat.gcd u n = 1
  · exact h
  let d := Nat.gcd u n
  have mpos : 0 < n/d := by
    by_cases e : n/d = 0
    · change d * (n/d) = n at eq
      rw [e,Nat.mul_zero] at eq
      omega
    · exact Nat.pos_of_ne_zero e
  have lt : n/d < n := by
    have p := Nat.mul_lt_mul_of_pos_right (show 1 < d by unfold d;omega) mpos
    rw [Nat.one_mul,show d*(n/d)=n from eq] at p
    exact p
  obtain ⟨t,et⟩ := Nat.gcd_dvd_left u n
  have div : n ∣ u*(n/d) := by
    refine ⟨t,?_⟩
    calc
      u*(n/d) = (d*t)*(n/d) := congrArg (fun z => z*(n/d)) et
      _ = d*(n/d)*t := by rw [Nat.mul_assoc,Nat.mul_comm t (n/d),← Nat.mul_assoc]
      _ = n*t := by rw [show d*(n/d)=n from eq]
  cases B with
  | nil => contradiction
  | cons x xs =>
    exact False.elim (no_return nd (x:=x) (by simp) lt (by omega) hn
      (complete_turn (cyclic_ring hn) (u:=u) (m:=n/d) div x))

theorem developing_free {n u : Nat} {B : List Nat} (hn : 1 < n)
    (bound : ∀ x ∈ B, x < 1 <<< n)
    (nd : (develop (track (rot n) u) B n).Nodup) :
    develop (track (rot n) u) B n ⊆ freeList (ring n) := by
  intro y hy
  obtain ⟨k,_,x,hx,rfl⟩ := develop_mem.mp hy
  have unit := stride_unit hn (by intro h;rw [h] at hx;contradiction) nd
  have A := cyclic_ring hn
  apply mem_free.mpr
  apply A.invariant (i:=u*k)
  refine ⟨bound _ hx,(A.free_test (bound _ hx)).mpr ?_⟩
  intro j hj e
  obtain ⟨i,hi,rfl⟩ := mod_mul_surj unit hj
  by_cases eq : i = 0
  · simp [eq]
  · exact False.elim (no_return nd hx hi eq hn ((A.reduce (u*i) x).trans e))

theorem maximum {n u : Nat} {B : List Nat} (hn : 1 < n)
    (bound : ∀ x ∈ B, x < 1 <<< n)
    (nd : (develop (track (rot n) u) B n).Nodup) :
    n * B.length ≤ F n ∧
    (n * B.length = F n ↔ ∀ x, FreeWord (ring n) x →
      x ∈ develop (track (rot n) u) B n) := by
  have sub := developing_free hn bound nd
  have le := count_bound nd sub
  rw [develop_length] at le
  refine ⟨le,?_,?_⟩
  · intro eq x hx
    by_cases h : x ∈ develop (track (rot n) u) B n
    · exact h
    · have sub' : x::develop (track (rot n) u) B n ⊆ freeList (ring n) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|m
        · exact mem_free.mpr hx
        · exact sub m
      have bad := count_bound (List.nodup_cons.mpr ⟨h,nd⟩) sub'
      rw [List.length_cons,develop_length,eq] at bad
      unfold F at bad
      omega
  · intro h
    have nd' : (freeList (ring n)).Nodup := List.nodup_range.sublist List.filter_sublist
    have ge := count_bound nd' (show freeList (ring n) ⊆ develop (track (rot n) u) B n
      from fun {x} hx => h _ (mem_free.mp hx))
    rw [develop_length] at ge
    exact Nat.le_antisymm le ge
end Gray06E

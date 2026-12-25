import Rotation
namespace Gray06E

theorem count_bound {L R : List Nat} (h : L.Nodup) (s : L ⊆ R) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have m : x ∈ R := s (by simp)
    have small : xs ⊆ R.erase x := by
      intro y hy
      rw [List.mem_erase_of_ne (show y ≠ x by intro e;subst y; contradiction)]
      exact s (List.mem_cons_of_mem _ hy)
    have a := ih nd small
    rw [List.length_erase_of_mem m] at a
    have pos : 0 < R.length := by cases R <;> simp_all
    simp only [List.length_cons]
    omega

theorem mod_mul_inj {a m : Nat} (cp : Nat.Coprime a m) {i j}
    (hi : i < m) (hj : j < m) (e : (a*i)%m = (a*j)%m) : i = j := by
  have div : m ∣ a*i - a*j := by
    have p : m ∣ a*i - a*j%m := by rw [← e];exact Nat.dvd_sub_mod _
    have q : m ∣ a*j - a*j%m := Nat.dvd_sub_mod _
    have z := Nat.dvd_sub p q
    rw [show a*i-a*j%m-(a*j-a*j%m) = a*i-a*j by
      have hi' := Nat.mod_le (a*i) m
      have hj' := Nat.mod_le (a*j) m
      omega] at z
    exact z
  rw [← Nat.mul_sub] at div
  have lt := Nat.eq_zero_of_dvd_of_lt (cp.symm.dvd_of_dvd_mul_left div) (by omega)
  have rev : m ∣ a*j-a*i := by
    have p : m ∣ a*j - a*i%m := by rw [e];exact Nat.dvd_sub_mod _
    have z := Nat.dvd_sub p (Nat.dvd_sub_mod (n:=m) (a*i))
    rw [show a*j-a*i%m-(a*i-a*i%m) = a*j-a*i by
      have hi' := Nat.mod_le (a*i) m
      have hj' := Nat.mod_le (a*j) m
      omega] at z
    exact z
  rw [← Nat.mul_sub] at rev
  have gt := Nat.eq_zero_of_dvd_of_lt (cp.symm.dvd_of_dvd_mul_left rev) (by omega)
  omega

theorem mod_mul_surj {a m : Nat} (cp : Nat.Coprime a m) {x} (hx : x < m) :
    ∃ i < m, (a*i)%m = x := by
  let L := (List.range m).map fun i => a*i%m
  have nd : L.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hi hj ne e =>
      ne (mod_mul_inj cp (List.mem_range.mp hi) (List.mem_range.mp hj) e)) List.nodup_range
  have hit : x ∈ L := by
    by_cases e : x ∈ L
    · exact e
    · have s : (x::L) ⊆ List.range m := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hm
        · exact List.mem_range.mpr hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
        exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
      have bad := count_bound (List.nodup_cons.mpr ⟨e,nd⟩) s
      simp [L] at bad
      omega
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
  exact ⟨i,List.mem_range.mp hi,eq⟩

theorem coset_unique {d a m c k i j : Nat} (hd : 0 < d)
    (cp : Nat.Coprime a m) (hc : c < d) (hk : k < d)
    (hi : i < m) (hj : j < m)
    (e : (c+d*a*i)%(d*m) = (k+d*a*j)%(d*m)) : c = k ∧ i = j := by
  rw [Nat.mul_assoc d a i,Nat.mul_assoc d a j] at e
  have e1 := congrArg (fun z => z%d) e
  have e2 := congrArg (fun z => z/d) e
  simp only [Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hk] at e1
  simp only [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hk,Nat.zero_add] at e2
  exact ⟨e1,mod_mul_inj cp hi hj e2⟩

theorem coset_cover {d a m z : Nat} (hd : 0 < d) (cp : Nat.Coprime a m) (hz : z < d*m) :
    ∃ c < d, ∃ i < m, (c+d*a*i)%(d*m) = z := by
  obtain ⟨i,hi,eq⟩ := mod_mul_surj cp ((Nat.div_lt_iff_lt_mul hd).mpr
    (show z < m*d by rw [Nat.mul_comm];exact hz))
  refine ⟨z%d,Nat.mod_lt _ hd,i,hi,?_⟩
  rw [Nat.mul_assoc,← Nat.add_mod_mod, Nat.mul_mod_mul_left,eq,Nat.mod_add_div,Nat.mod_eq_of_lt hz]
end Gray06E

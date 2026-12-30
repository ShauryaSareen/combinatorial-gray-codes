import Init
namespace Ex.Code
theorem down {x y m n : Nat} (d : m∣n) (e : x%n=y%n) : x%m=y%m := by
  rw [← Nat.mod_mod_of_dvd x d,e,Nat.mod_mod_of_dvd y d]
theorem moveEq {u v d m : Nat} (h : m∣87372) (e : u%87372=(v+d)%87372) (hd : d%m=0) :
    v%m=u%m := by
  rw [down h e,Nat.add_mod,hd,Nat.add_zero,Nat.mod_mod]
theorem returnEq {u v d : Nat} (e : u%87372=(v+d)%87372) (f : v%262116=u%262116) :
    87372 ∣ d := by
  have h := (down (by decide : 87372∣262116) f).trans e
  clear e f
  omega
theorem loopD {d : Nat} (a : d%809=0) (b : d%2=0)
    (rule : ∀ n : Nat, 7281∣n*d → 2∣n*d → 87372∣n*d) : d%87372=0 := by
  have even (n : Nat) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero b) n
  have step (n m k : Nat) (e : n*m=87372) (q : 7281∣n*k) (l : k∣d) : m∣d := by
    apply Nat.dvd_of_mul_dvd_mul_left (k:=n) (by cases n <;> simp_all)
    rw [e]
    exact rule n (Nat.dvd_trans q (Nat.mul_dvd_mul_left _ l)) (even n)
  have l := step 18 4854 809 rfl (by decide) (Nat.dvd_of_mod_eq_zero a)
  have l' := step 6 14562 4854 rfl (by decide) l
  exact Nat.mod_eq_zero_of_dvd (step 1 87372 14562 rfl (by decide) l')

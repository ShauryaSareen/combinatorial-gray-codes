import States
namespace Edits
open Phase

def badTail (q : Phase) (v : W) : Prop := ∃ t b, v = t ++ Z b ∧ live q t

def bad : PredW
  | [] => False
  | false::t => bad t
  | true::t => badTail start t

theorem badZero (a : Nat) (t : W) (e : badTail start t) : bad (Z a ++ true::t) := by
  induction a with
  | zero => exact e
  | succ a ih => exact ih

def tc (q : Phase) (m : Nat) : Nat :=
  match q with
  | done => 0
  | start => 1+2*m+C2 m
  | _ => 1+m

def advance (q : Phase) : PredW
  | [] => False
  | b::t => badTail (child q b) t

theorem tailCount (m : Nat) (q : Phase) : num m (badTail q) ≤ tc q m := by
  classical
  induction m generalizing q with
  | zero =>
    have x : ¬badTail done [] := by rintro ⟨t,b,_,h⟩; exact dead t h
    cases q <;> simp [num_zero,tc,C2,x] <;> split <;> omega
  | succ m ih =>
    by_cases e : q = done
    · subst q
      rw [num_none (by rintro w _ ⟨t,b,_,h⟩;exact dead t h)]
      exact Nat.zero_le _
    have e₁ := num_one (n:=m+1) (x:=Z (m+1)) (p:=fun w => w=Z (m+1)) (fun _ _ h => h)
    have e₂ : num (m+1) (badTail q) ≤ num (m+1) (fun w => w=Z (m+1)) +
        num (m+1) (advance q) := by
      apply num_split
      rintro w hw ⟨t,b,rfl,h⟩
      cases t with
      | nil =>
        simp [Z] at hw
        subst b
        exact .inl rfl
      | cons c t => exact .inr ⟨t,b,rfl,h⟩
    have u : num (m+1) (advance q) ≤ tc (child q false) m + tc (child q true) m :=
      Nat.add_le_add (ih _) (ih _)
    have r : tc q (m+1) = 1+ (tc (child q false) m + tc (child q true) m) := by
      cases q <;> simp [tc,child,C2] at * <;> omega
    omega

theorem badCount (k : Nat) : num k bad ≤ C3 (k+2) := by
  induction k with
  | zero => rw [num_none (by intro w e;rw [List.length_eq_zero_iff.mp e];exact id)];exact Nat.zero_le _
  | succ k ih =>
    have r : num (k+1) bad = num k bad + num k (badTail start) := rfl
    have h := tailCount k start
    simp only [tc] at h
    rw [r,show k+1+2 = k+2+1 by omega,C3,C2,C2]
    omega

-- Visit one prescribed, legal representative for each word in a finite language.
def imageSpec (k : Nat) (p : PredW) (f : W → W) : PredW :=
  fun x => ∃ w : W, w.length=k ∧ p w ∧ x = f w

theorem sweep (k n B : Nat) (p : PredW) (f : W → W)
    (ok : ∀ w : W, w.length=k → p w → (f w).length=n ∧ Legal B (f w)) :
    Loop B (Z n) (2*n*num k p) (imageSpec k p f) := by
  classical
  induction k generalizing p f with
  | zero =>
    rw [num_zero]
    split
    next e =>
      rw [Nat.mul_one]
      have a := ok [] rfl e
      apply (direct a.2 a.1).relax (Nat.le_refl _)
      rintro x ⟨w,h,_,rfl⟩
      rw [List.length_eq_zero_iff.mp h]
    next e =>
      rw [Nat.mul_zero]
      apply Tour.stay (legalZero _ _)
      rintro x ⟨w,h,b,_⟩
      rw [List.length_eq_zero_iff.mp h] at b
      contradiction
  | succ k ih =>
    rw [num_succ,Nat.mul_add]
    have sub (b : Bool) := ih (fun w => p (b::w)) (fun w => f (b::w))
      (fun w e => ok _ (by simp [e]))
    apply (sub false).join (sub true)
    rintro x ⟨w,e,h,rfl⟩
    cases w with
    | nil => simp at e
    | cons b v =>
      cases b
      · exact .inl ⟨v,by simpa using e,h,rfl⟩
      · exact .inr ⟨v,by simpa using e,h,rfl⟩

def repair (k : Nat) (r : W → W) := imageSpec k bad (fun w => r w ++ [false])

theorem repairWalk (k B : Nat) (hb : k ≤ B) (r : W → W) (hr : ∀ w, (r w).length=w.length) :
    Loop B (Z (k+1)) (2*(k+1)*C3 (k+2)) (repair k r) := by
  have h := sweep k (k+1) B bad (fun w => r w ++ [false]) (by
    intro w e _
    exact ⟨by simp [hr,e],legalBlank (by simp [hr,e];omega) (by simp)⟩)
  exact h.relax (Nat.mul_le_mul_left _ (badCount k)) (fun _ e => e)
end Edits

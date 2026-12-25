import Row.Gap
namespace DD
variable {x y z : W} {i j k n m p : Nat}

-- All words are read as their periodic continuation.
def Nonzero (x : W) := ∃ i, x i = true
def Constant (x : W) := ∀ i, x i = x 0
def Root (x : W) (p : Nat) :=
  0<p ∧ Per x p ∧ ∀ i, 0<i → Per x i → p≤i
theorem Per.root (a : Per x n) (b : 0<n) : ∃ p, Root x p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ i, 0<i → Per x i → n≤i
    · exact ⟨n,b,a,h⟩
    apply Classical.byContradiction; intro q
    exact h (fun i l t => Nat.le_of_not_lt (fun g => q (ih i g t l)))

theorem Root.dvd (a : Root x p) (v : Per x i) : p ∣ i := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_zero_of_not_pos; intro z
  have h := a.2.2 _ z ((a.2.1.red i).trans v)
  exact Nat.not_le_of_lt (Nat.mod_lt _ a.1) h

theorem Root.good (a : Root x p) (h : p=n ∨ P x p=false) : Good x n := by
  intro i u v b
  rcases h with h|h
  · have := a.2.2 _ u b; omega
  obtain ⟨c,rfl⟩ := a.dvd b
  clear u v b
  induction c with
  | zero => simp [P]
  | succ c ih =>
    rw [Nat.mul_succ,Nat.add_comm,pa,show R x p=x from a.2.1,h,ih];rfl

theorem good_iff (a : Root x p) (v : Per x n) (hn : 0<n) :
    Good x n ↔ p=n ∨ P x p=false := by
  refine ⟨fun g => ?_,a.good⟩
  have := a.2.2 _ hn v
  by_cases c : p=n
  · exact Or.inl c
  exact Or.inr (g p a.1 (by omega) a.2.1)

theorem Nonzero.odd (h : Nonzero x) : ∃ t, P x t=true := by
  obtain ⟨i,t⟩ := h
  cases b : P x i with
  | true => exact ⟨i,b⟩
  | false => exact ⟨i+1,by rw [P,b,t];rfl⟩
theorem Nonzero.rot (h : Nonzero x) (a : Per x n) (b : i≤n) : Nonzero (R x i) := by
  obtain ⟨k,g⟩ := h
  exact ⟨n-i+k,by rw [R,←Nat.add_assoc,Nat.add_sub_of_le b,a.atAdd,g]⟩
theorem Big.head (h : Big x) (z : Nonzero x) : x 0=true := by
  obtain ⟨i,s⟩ := z
  exact lead1 (by simpa [R] using s) (h i)
theorem Small.last (h : Small x) (a : Per x (k+1)) (z : Nonzero x) : R x k 0=true := by
  obtain ⟨r,t⟩ := z.odd
  have b : EqP x (R x (k+1)) r := by rw [show R x (k+1)=x from a]; exact erefl _ _
  simpa [R] using beforeOne h b t

theorem Small.top (h : Small x) (a : Per x (k+1)) (z : Nonzero x) : Big (R x k) := by
  intro i
  have c := h.last a z
  cases b : R (R x k) i 0 with
  | false => exact (fbit b c).le
  | true =>
    intro q
    have f := (eq1 c b).shrink (oneP c) q
    rw [rr,rr,rr,show k+(i+1)=k+1+i by omega,a.add,show R x (k+1)=x from a] at f
    exact h _ f

theorem Big.bottom (h : Big x) (a : Per x (k+1)) (z : Nonzero x) : Small (R x 1) := by
  obtain ⟨i,b,t⟩ := leastRot a (by omega)
  have U := t.top (a.rot i) (z.rot a (by omega))
  rw [rr] at U
  have L := U (k+1+(k+1)-(i+k))
  rw [rr,Nat.add_sub_of_le (show i+k≤k+1+(k+1) by omega),a.add,show R x (k+1)=x from a] at L
  have Q := L.antisym (h _)
  have H : R x 1=R x i := by
    calc
      R x 1 = R (R x (i+k)) 1 := by rw [←Q]
      _ = R x i := by rw [rr,show i+k+1=k+1+i by omega,a.add]
  rwa [H]

theorem Good.rot (h : Good x (k+1)) (a : Per x (k+1)) : Good (R x 1) (k+1) := by
  intro i l u v
  have t := v.rot k
  rw [rr,Nat.add_comm 1 k,show R x (k+1)=x from a] at t
  rw [t.par,h _ l u t]

-- Reverse reflected Gray order takes the largest forward rotation first.
structure OriginalNext (n : Nat) (x y : W) : Prop where
  pos : 0<n
  px : Per x n
  py : Per y n
  bx : Big x
  by' : Big y
  lt : y ≺ x
  gap : ∀ z, Per z n → Big z → y ≺ z → z ≺ x → False

theorem nzAbove (b : x ≺ y) : Nonzero y := by
  obtain ⟨i,f⟩ := b
  apply Classical.byContradiction; intro q
  have t : ∀ i, P y i=false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [P,ih,Bool.eq_false_iff.mpr (fun e => q ⟨k,e⟩)];rfl
  exact Bool.false_ne_true ((t _).symm.trans f.odd)

theorem translate (h : OriginalNext (k+1) x y) (z : Nonzero y) : Next (k+1) (R x 1) (R y 1) := by
  have a := nzAbove h.lt
  have l := h.bx.head a
  have r := h.by'.head z
  refine ⟨h.pos,h.px.rot _,h.py.rot _,h.bx.bottom h.px a,h.by'.bottom h.py z,
    (eq1 r l).shrink (oneP r) h.lt,?_⟩
  intro u p s A B
  have Z := nzAbove A
  have L := s.last p Z
  apply h.gap _ (p.rot k) (s.top p Z)
  · apply (eq1 L r).down (oneP L)
    rwa [rr,show R u (k+1)=u from p]
  · apply (eq1 l L).down (oneP l)
    rwa [rr,show R u (k+1)=u from p]

theorem original (h : OriginalNext n x y) (g : Good x n) : Edge x y n := by
  have a := nzAbove h.lt
  have l := h.bx.head a
  have N := h.pos
  cases n with
  | zero => omega
  | succ k =>
    by_cases z : Nonzero y
    · obtain ⟨i,b,e,t⟩ := forward (translate h z) (g.rot h.px)
      have ne : i≠k := by
        intro f; apply e
        rw [f,R,R,Nat.add_comm 1 k]
        simpa [l,h.by'.head z] using
          (h.px.atAdd 0).trans (l.trans ((h.by'.head z).symm.trans (h.py.atAdd 0).symm))
      refine ⟨1+i,by omega,e,fun j d w => ?_⟩
      cases j with
      | zero => exact l.trans (h.by'.head z).symm
      | succ j => simpa [R,Nat.add_comm 1 j] using t j (by omega) (by omega)
    · have r : y 0=false := Bool.eq_false_iff.mpr (fun t => z ⟨0,t⟩)
      by_cases d : k=0
      · exact ⟨0,by omega,by rw [r,l];decide,fun j b w => by omega⟩
      have M := h.bx.bottom h.px a
      have X := startsZero M (g.rot h.px) (by omega)
      let u : W := fun _ => true
      have H : u 0=true := rfl
      have D : Big u := fun _ => irr _
      exact False.elim (h.gap u rfl D (fbit r H)
        ((eq1 l H).down (oneP l) (fbit X rfl)))

/-- Main theorem in the reverse order. p is the primitive root length. -/
theorem degni_drisko (h : OriginalNext n x y) (a : Root x p)
    (exceptionExcluded : p=n ∨ P x p=false) : Edge x y n :=
  original h (a.good exceptionExcluded)

def Prime (n : Nat) := 1<n ∧ ∀ i, i ∣ n → i=1 ∨ i=n
theorem prime_forward (h : Next n x y) (a : Prime n) (v : ¬Constant x) : Edge x y n := by
  obtain ⟨p,r⟩ := h.px.root h.pos
  rcases a.2 p (r.dvd h.px) with u|u
  · subst p
    exact False.elim (v (fun i => by simpa [Nat.mod_one] using (r.2.1.bit i).symm))
  exact forward h (r.good (Or.inl u))
end DD

import Prime
namespace DD
variable {x y z : W} {i j n : Nat}

/-- A value comparison can be truncated at every earlier coordinate. -/
theorem truncVal (h : value x n ≤ value y n) (t : i≤n) :
    value x i ≤ value y i := by
  induction n with
  | zero => simp [show i=0 by omega,value]
  | succ n ih =>
    by_cases e : i=n+1
    · rwa [e]
    apply ih _ (by omega)
    rw [value,value] at h
    cases a : P x (n+1) <;> cases b : P y (n+1) <;> simp [a,b] at h <;> omega

theorem sameVal (e : value x i = value y i) : EqP x y i := by
  induction i with
  | zero => intro _ a;omega
  | succ i ih =>
    have q := ih (Nat.le_antisymm (truncVal (Nat.le_of_eq e) (by omega)) (truncVal (Nat.le_of_eq e.symm) (by omega)))
    apply q.ext
    rw [value,value,q.value_eq,P,P,q.par] at e
    cases a : P y i <;> cases b : x i <;> cases c : y i <;> simp [a,b,c] at *

theorem valueSplit (p : EqP x y i) (j : Nat) :
    value x (i+j) ≤ value y (i+j) ↔
    if P x i then value (R y i) j ≤ value (R x i) j
    else value (R x i) j ≤ value (R y i) j := by
  have aux : ∀ (z : W) (k : Nat), (value z (i+k) : Int) =
      (value z i : Int)*2^k + (if P z i then (2:Int)^k-1-value (R z i) k
        else (value (R z i) k : Int)) := by
    intro z k
    induction k with
    | zero => simp [value]
    | succ k ih =>
      rw [←Nat.add_assoc, value, value.eq_2 (R z i) k,Int.natCast_add,Int.natCast_mul,
        Int.natCast_add,Int.natCast_mul,ih,Int.pow_succ,←Int.mul_assoc, Nat.add_assoc, pa z i (k+1)]
      cases P z i <;> cases P (R z i) (k+1) <;> simp <;> omega
  rw [←Int.ofNat_le,aux,aux,p.value_eq,p.par]
  cases P y i <;> simp <;> omega

theorem maxVal (b : Big x) (i k : Nat) :
    value (R x i) k ≤ value x k := by
  by_cases h : k=0
  · simp [h,value]
  apply Nat.le_of_not_lt
  intro e
  have ne : ¬ EqP x (R x i) k := fun t => Nat.ne_of_lt e t.value_eq
  have s := (b i).strict (fun r => ne (by rw [r];exact erefl _ _))
  obtain ⟨j,f⟩ := s
  have l : j<k := Nat.lt_of_not_ge (fun t => ne (f.eq.sym.sub t))
  have := f.rank_lt l
  omega

theorem splitClash (hx : Big x) (hy : Big y)
    (py : Per y n) (pz : Per z n)
    (p : P x n = false) (ed : Edge x y n)
    (a : value y n < value z n) (b : value z n < value x n)
    (ij : i+j=n) (rot : value x n ≤ value (R z i) n)
    (w : W) (l : EqP w (R z i) j) (r : EqP (R w j) x i)
    (seam : value w n ≤ value x n) : False := by
  have hxz := truncVal (Nat.le_of_lt b) (show i≤n by omega)
  have hzy := truncVal (Nat.le_of_lt a) (show i≤n by omega)
  have t := truncVal rot (show j≤n by omega)
  have u := truncVal seam (show j≤n by omega)
  rw [l.value_eq] at u
  have f := sameVal (Nat.le_antisymm t u)
  have g := l.tr f.sym
  have ji : j+i=n := by omega
  have q := valueSplit f i
  have h := valueSplit g i
  rw [ji,rr,ij,show R z n = z from pz] at q
  rw [ji,r.value_eq,g.par] at h
  have Q := q.mp rot
  have H := h.mp seam
  have odd : P x j=true := by
    cases e : P x j with
    | true => rfl
    | false =>
      simp only [e,Bool.false_eq_true,↓reduceIte] at Q H
      have eq := sameVal (show value x i = value z i by omega)
      have d := maxVal hx i j
      have e' := pa x j i
      have tt := sameVal (show value (R x j) i = value x i by omega)
      rw [ji,p,e,tt.par] at e'
      simp at e'
      have C := valueSplit eq j
      rw [ij,e'] at C
      simp at C
      exact False.elim (Nat.not_le_of_lt b (C.mpr (by omega)))
  simp [odd] at Q H
  have m := maxVal hy j i
  have c := truncVal (Nat.le_of_lt (Nat.lt_trans a b)) (show j≤n by omega)
  by_cases d : value y j=value x j
  · have J := valueSplit (sameVal d.symm) i
    rw [ji,odd] at J
    simp at J
    exact Nat.not_le_of_lt (Nat.lt_trans a b) (J.mpr (by omega))
  obtain ⟨k,_,ne,rest⟩ := ed
  have kj : k<j := Nat.lt_of_not_ge (fun v =>
    d (EqP.value_eq (x:=y) (y:=x) (k:=j) (fun s hs => (rest s (by omega) (by omega)).symm)))
  have tail : EqP (R y j) (R x j) i := fun s hs => (rest (j+s) (by omega) (by omega)).symm
  have hm := tail.value_eq
  have zy := sameVal (show value z i=value y i by omega)
  have A := pa x j i
  rw [ji,p,odd,←tail.par,←(sameVal (show value y i=value (R y j) i by omega)).par] at A
  simp at A
  have I := valueSplit zy.sym j
  rw [ij,A] at I
  simp at I
  have B := valueSplit (sameVal (show value (R y j) i=value y i by omega)) j
  rw [ij,rr,ji,show R y n=y from py,←(sameVal (show value y i=value (R y j) i by omega)).par,A] at B
  simp at B
  have J := B.mp (maxVal hy j n)
  omega

/-- Lemma 1. x=C, y=A, z=D. The window is read in z followed by x.
No primitivity assumption on C. -/
theorem boundary (h : OriginalNext n x y) (p : P x n=false) (ed : Edge x y n)
    (pz : Per z n) (a : y ≺ z) (b : z ≺ x) :
    ∃ i, i<n ∧ value x n < value (R (fun k => if k<n then z k else x (k-n)) i) n := by
  have hn := h.pos
  obtain ⟨i,_,bound,best⟩ := chooseBest (R z) (fun _ => True)
    (fun u v => v ≼ u) irr (fun u v => (total v u))
    (fun l r => r.tr l) 0 (n-1) trivial (by omega)
  have big : Big (R z i) := by
    intro j
    rw [rr,←pz.red (i+j)]
    exact best _ trivial (Nat.le_sub_one_of_lt (Nat.mod_lt _ hn))
  have min : z ≼ R z i := by simpa using best 0 trivial (by omega)
  have mid : x ≼ R z i := fun t => h.gap _ (pz.rot _) big (a.transLe min) t
  have le : value x n ≤ value (R z i) n :=
    Nat.le_of_not_lt (fun e => mid ((rank_lt (pz.rot i) h.px hn).mp e))
  refine ⟨i,by omega,Nat.lt_of_not_ge (fun v => ?_)⟩
  apply splitClash h.bx h.by' h.py pz p ed ((rank_lt h.py pz hn).mpr a)
    ((rank_lt pz h.px hn).mpr b) (j:=n-i) (by omega) le _ _ _ v
  · intro k u; simp [R,show i+k<n by omega]
  · intro k u
    simp [R,show i+(n-i+k)=n+k by omega,show ¬n+k<n by omega]
end DD

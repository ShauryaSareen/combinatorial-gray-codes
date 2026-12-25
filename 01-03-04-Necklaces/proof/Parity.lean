import Fixed

/-! A half-turn contributes exactly (q+1)^(n/2). For binary length four,
include the one-step rotation. A path forces signed imbalance at most one. -/
namespace W1
open Classical
noncomputable section
variable {n q k : Nat} {h : 0<n} {A : Fin n → Prop}

theorem half (D : AllWords n q) (h : 0<n) (half : n=k+k) :
    contrib h D k = ((q+1:Int)^(n/2)) := by
  have inv : ∀ i, sh h k (sh h k i)=i := by
    intro i;rw [←sh_add,←half,←sh_red h n,Nat.mod_self,sh_id]
  have free : ∀ i, sh h k i≠i := by
    intro i e
    have t : (k+i.val)%n=i.val := congrArg Fin.val e
    by_cases u : k+i.val<n
    · rw [Nat.mod_eq_of_lt u] at t;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at t;omega
  rw [←whole]
  suffices s : ∀ A, invariant h k A → total D h k A=((q+1:Int)^(size A/2)) by
    rw [s _ (fun _ => Iff.rfl),sizeU]
  intro A a
  induction bound : size A using Nat.strongRecOn generalizing A with
  | ind b ih =>
    by_cases v : ∃ i, A i
    · obtain ⟨i,e⟩ := v
      let L := fun j => j=i ∨ j=sh h k i
      have li : L i := .inl rfl
      have u : ∀ r, L r → A r := by
        rintro r (rfl|rfl)
        · assumption
        exact (a i).mpr e
      have sz : size L=2 := by
        rw [sizeList (l:=[i,sh h k i]) (by simp [Ne.symm (free i)]) (by simp [L])]
        rfl
      have j : invariant h k L := by
        intro r
        constructor
        · rintro (e|e)
          · exact .inr ((inv r).symm.trans (congrArg (sh h k) e))
          exact .inl (sh_inj h k e)
        rintro (rfl|rfl)
        · exact .inr rfl
        exact .inl (inv i)
      have sub : size (minus A L)<b := by rw [←bound]; exact sizeLt (fun _ t => t.1) i (fun t => t.2 li) e
      have p := sizePart u
      rw [productRule D i e li j u,evenFactor _ _ (by omega),ih _ sub _ (fun r => by simp [minus,a r,j r]) rfl]
      · rw [show b/2=size (minus A L)/2+1 by omega,Int.pow_succ,Int.mul_comm]
        simp
      intro w g r r'
      rcases r' with rfl|rfl
      · rfl
      exact congrFun g i
    have w : ∀ i, ¬A i := fun i a => v ⟨i,a⟩
    have t : size A=0 := sizeList (l:=[]) (by simp) (by simp [w])
    rw [noActive D w,←bound,t];simp

theorem firstShift (D : AllWords n q) (h : 0<n) (even : n%2=0) :
    contrib h D 1=q+1 := by
  have all : ∀ w, rot h 1 w=w → ∀ j, w j=w ⟨0,h⟩ := by
    intro w e j
    have fix : ∀ a, rot h a w=w := by
      intro a
      induction a with
      | zero => funext i;simp [rot,sh_id]
      | succ a ih => rw [←rot_add h 1 a,ih,e]
    have t := congrFun (fix j.val) ⟨0,h⟩
    simpa [rot,sh,Nat.mod_eq_of_lt j.isLt] using t
  rw [←whole,productRule D ⟨0,h⟩ trivial (show U n ⟨0,h⟩ from trivial) (fun _ => Iff.rfl)
    (fun _ g => g) (fun w r j _ => all w r j),sizeU,evenFactor _ _ even,
    noActive D (fun _ t => t.2 t.1)]
  simp

theorem lower (D : AllWords n q) (h : 0<n) (even : n%2=0) (p : q≥1)
    (extra : ¬(n=2 ∧ q=1)) : (n:Int)<T (List.range n) (contrib h D) := by
  by_cases four : n=4 ∧ q=1
  · obtain ⟨rfl,rfl⟩ := four
    have z := contribNN D h 0
    have a := firstShift D h even
    have b : contrib h D 2=4 := by rw [half D h (by decide)];decide
    have c := contribNN D h 3
    change (4:Int)<T [0,1,2,3] (contrib h D)
    simp only [T_nil,T_cons];omega
  have big : n<(q+1)^(n/2) := by
    by_cases e : n=2
    · rw [e];simp;omega
    by_cases g : n=4
    · rw [g]
      have : 4<3^(4/2) := by decide
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_left (by omega) _)
    have aux : ∀ d : Nat, 3≤d → d+d<2^d := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        intro u
        by_cases t : d=2
        · subst d;decide
        have := ih (by omega)
        rw [Nat.pow_succ];omega
    have := aux (n/2) (by omega)
    exact Nat.lt_of_lt_of_le (show n<2^(n/2) by omega) (Nat.pow_le_pow_left (by omega) _)
  have t := T_le (l:=List.range n) (f:=contrib h D) (fun i _ => contribNN D h i)
    (List.mem_range.mpr (show n/2<n by omega))
  rw [half D h (by omega)] at t
  have a := Int.ofNat_lt.mpr big
  rw [Int.natCast_pow,Int.natCast_add] at a
  simp only [Int.natCast_one] at a
  omega

theorem signedEdge {x y : W n} (s : Step x y) : signed x+signed y=0 := by
  have := wtStep s
  unfold signed sign; split <;> split <;>omega

theorem roadBound {l : List (W n)} {s t} (r : Road Step s t l) :
    T l signed=0 ∨ T l signed=signed s := by
  induction r with
  | one => simp
  | cons g _ ih =>
    rw [T_cons]
    rcases ih with e|e
    · simp [e]
    exact .inl (by rw [e,signedEdge g])

theorem obstruction (h : 0<n) (even : n%2=0) (p : q≥1) (extra : ¬(n=2 ∧ q=1))
    (s t) : ¬ Tour (V n q) (RR h) Step s t := by
  rintro ⟨l,r,v,d,m⟩
  have g : OneEach h q l := ⟨v,d,m⟩
  obtain ⟨D⟩ := allWords g
  have a := lower D h even p extra
  rw [doubleCount D g] at a
  rcases roadBound r with e|e
  · rw [e,Int.mul_zero] at a;omega
  rw [e] at a
  unfold signed sign at a
  split at a <;> omega
end
end W1

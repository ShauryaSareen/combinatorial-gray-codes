import GapBound
open DD Flux BandFlow Spectral
namespace Ladder
variable {n k r a : Nat} {C : List (Word n)} {f : Fn n}

def Z : Fn n := fun _ => 0
def slice (k : Nat) (f : Fn n) : Fn n := fun x => if weight x=k then f x else 0
def downN : Nat → Fn n → Fn n
  | 0, f => f
  | i+1, f => D (downN i f)

theorem sq_pos (h : Full C) (ne : f ≠ Z) : 0<sq C f := by
  obtain ⟨x,m⟩ : ∃ x, f x≠0 := Classical.byContradiction fun bad =>
    ne (funext fun x => Classical.byContradiction fun t => bad ⟨x,t⟩)
  have u : f x*f x≠0 := fun q => m ((Int.mul_eq_zero.mp q).elim id id)
  have := nn (f x)
  have aux (l : List (Word n)) (p : x∈l) : 0<sq l f := by
    induction l with
    | nil => simp at p
    | cons y l ih =>
      change 0<f y*f y+sq l f
      rcases List.mem_cons.mp p with e|p
      · rw [←e];have := sqNN l f;omega
      · have := nn (f y);have := ih p;omega
  exact aux _ (h.2 x)

theorem positive (h : Full C) {c : Int} (hc : 0<c) (ne : f ≠ Z)
    (u : ∀ x,U (D f) x+c*f x=0) : False := by
  have w : sq C (D f)+c*sq C f=0 := by
    unfold sq
    rw [←adj h]
    unfold dot
    rw [←totalMul,←totalAdd,←totalZero C]
    apply total_eq
    intro x _
    rw [←Int.mul_assoc,←Int.add_mul,u,Int.zero_mul]
  have := sqNN C (D f)
  have := Int.mul_pos hc (sq_pos h ne)
  omega

theorem opZero (b : Bool) : op (n:=n) b Z=Z := by
  funext x;simp [op,step,Z,totalZero]

theorem dnZero (a : Nat) : downN (n:=n) a Z=Z := by
  induction a with
  | zero => rfl
  | succ i ih => rw [downN,ih];exact opZero _

theorem dnNext (a : Nat) (f : Fn n) : downN a (D f) = downN (a+1) f := by
  induction a with
  | zero => rfl
  | succ i ih => rw [downN,ih];rfl

theorem dnLayer (l : Layer k f) (le : a≤k) : Layer (k-a) (downN a f) := by
  induction a with
  | zero => exact l
  | succ a ih =>
    rw [downN]
    apply down
    rw [show k-(a+1)+1=k-a by omega]
    exact ih (by omega)

theorem line (b : Bool) (f g : Fn n) (c : Int) (x : Word n) :
    op b (fun y => f y + c*g y) x=op b f x+c*op b g x := by
  unfold op
  rw [←totalMul,←totalAdd]
  apply total_eq
  intro i _
  by_cases t : x i=b <;> simp [step,t]

theorem ladder (l : Layer k f) (le : a≤k) :
    ∀ x, downN (a+1) (U f) x = U (D (downN a f)) x+
      (((a:Int)+1)*((n:Int)-2*k+a))*downN a f x := by
  induction a with
  | zero =>
    intro x
    simp only [downN,Int.natCast_zero,Int.zero_add,Int.add_zero,Int.one_mul]
    have := comm f x
    by_cases e : weight x=k
    · rw [e] at this;omega
    rw [l x e,Int.mul_zero] at this ⊢;omega
  | succ a ih =>
    have u := funext (ih (by omega))
    intro x
    rw [downN,u,D,line]
    have v := comm (downN (a+1) f) x
    have w : D (U (downN (a+1) f)) x =
        U (D (downN (a+1) f)) x + ((n:Int)-2*(k: Int)+2*(a+1))*downN (a+1) f x := by
      by_cases e : weight x=k-(a+1)
      · rw [show (weight x:Int)=(k:Int)-((a:Int)+1) by omega] at v
        grind
      rw [dnLayer l le x e,Int.mul_zero] at v ⊢;omega
    change D (U (downN (a+1) f)) x + _ = _
    rw [w]
    simp only [downN,Int.natCast_succ]
    grind

theorem dn_cancel {f g : Fn n} (q : ∀ x,f x+g x=0) (a : Nat) :
    ∀ x,downN a f x + downN a g x=0 := by
  induction a with
  | zero => exact q
  | succ a ih =>
    intro x
    rw [downN,downN]
    unfold D op
    rw [←totalAdd,←totalZero (List.finRange n)]
    apply total_eq;intro i _
    by_cases t : x i=false <;> simp [step,t,ih]

def sumFlip (f : Fn n) (x : Word n) := Flux.total (fun i => f (changeBit x i)) (List.finRange n)

theorem pair {f : Fn n} (eq : ∀ x,band r x → sumFlip f x=0)
    (lo : r≤k+1) (hi : k+1≤n-r) :
    ∀ x, U (slice k f) x+D (slice (k+2) f) x=0 := by
  intro x
  unfold U D op
  rw [←totalAdd]
  by_cases h : weight x=k+1
  · rw [←eq x ⟨by omega,by omega⟩]
    apply total_eq
    intro i _
    have v := changeWeight x i
    cases t : x i with
    | true => simp [step,slice,t,show weight (changeBit x i)=k by have := v.1 t;omega]
    | false => simp [step,slice,t,show weight (changeBit x i)=k+2 by have := v.2 t;omega]
  rw [←totalZero (List.finRange n)]
  apply total_eq
  intro i _
  have v := changeWeight x i
  cases t : x i with
  | true => simp [step,slice,t,show weight (changeBit x i)≠k by have := v.1 t;omega]
  | false => simp [step,slice,t,show weight (changeBit x i)≠k+2 by have := v.2 t;omega]

theorem bottom (h : Full C) (odd : n%2=1) (size : 2*r<n)
    (support : ∀ x, ¬band r x → f x=0)
    (eq : ∀ x, band r x → sumFlip f x=0) : slice r f=Z := by
  apply Classical.byContradiction
  intro ne
  have travel (a : Nat) (par : a%2=0) (lim : a≤n-2*r+1) :
      downN a (slice (r+a) f) ≠ Z := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases b : a=0
      · subst a;exact ne
      obtain ⟨j,rfl⟩ : ∃ j,a=j+2 := ⟨a-2,by omega⟩
      have nz := ih j (by omega) (by omega) (by omega)
      have l : Layer (r+j) (slice (r+j) f) := by intro x u;simp [slice,u]
      have p := pair (k:=r+j) eq (by omega) (by omega)
      have z := dn_cancel p (j+1)
      intro g
      rw [←Nat.add_assoc] at g
      apply positive h (c:=((j:Int)+1)*((n:Int)-2*(r+j:Nat)+j))
          (Int.mul_pos (by omega) (by omega)) nz
      intro x
      specialize z x
      rw [ladder l (by omega),dnNext,g] at z
      exact (Int.add_zero _).symm.trans z
  have out : slice (r+(n-2*r+1)) f=Z := by
    funext x
    unfold slice
    split
    · exact support x (by unfold band; omega)
    rfl
  exact travel (n-2*r+1) (by omega) (by omega) (by rw [out,dnZero])

def flipAll (x : Word n) : Word n := fun i => !(x i)

theorem wt_neg (x : Word n) : weight (flipAll x)+weight x=n := by
  have aux (L : List (Fin n)) : (L.filter (flipAll x)).length+(L.filter x).length=L.length := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      have u : flipAll x i= !(x i) := rfl
      cases v : x i <;> simp [u,v] <;> omega
  simpa [weight] using aux (List.finRange n)

theorem neg_band (x : Word n) : band r (flipAll x) ↔ band r x := by
  have := wt_neg x;unfold band;omega

theorem reflected (f : Fn n) (x : Word n) :
    sumFlip (f ∘ flipAll) x=sumFlip f (flipAll x) := by
  unfold sumFlip
  apply total_eq
  intro i _
  have u : flipAll (changeBit x i)=changeBit (flipAll x) i := by
    funext j;by_cases v : j=i <;>simp [flipAll,changeBit,v]
  simp [u]

/-- The raw adjacency of every symmetric even-level band is nonsingular over the integers. -/
theorem nonsingular (h : Full C) (odd : n%2=1)
    (support : ∀ x, ¬band r x → f x=0)
    (eq : ∀ x, band r x → sumFlip f x=0) : f=Z := by
  induction s : n-r using Nat.strongRecOn generalizing r with
  | ind s ih =>
    by_cases le : 2*r<n
    · have left := bottom h odd le support eq
      have right := bottom (r:=r) (f:=f ∘ flipAll) h odd le
        (fun x t => support _ (fun m => t ((neg_band x).mp m)))
        (fun x t => (reflected f x).trans (eq _ ((neg_band x).mpr t)))
      refine ih (n-(r+1)) (by omega) (r:=r+1) ?_ ?_ rfl
      · intro x g
        by_cases u : band r x
        · unfold band at g u
          rcases (show weight x=r ∨ weight (flipAll x)=r by have := wt_neg x;omega) with t|t
          · simpa [slice,t,Z] using congrFun left x
          · have j : flipAll (flipAll x)=x := by funext i; simp [flipAll]
            simpa [slice,t,Z,j] using congrFun right (flipAll x)
        exact support x u
      · intro x u;exact eq _ (by unfold band at *;omega)
    funext x
    by_cases t : r>n
    · exact support _ (by unfold band;omega)
    exact support _ (by unfold band;omega)
end Ladder
#print axioms Ladder.nonsingular

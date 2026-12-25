import Incidence
open DD Flux BandFlow
namespace Spectral
variable {n k : Nat} {C : List (Word n)} {f : Fn n}
def bit (i : Fin n) : Fn n := fun x => if x i then 1 else 0
def Balanced (C : List (Word n)) (f : Fn n) := ∀ i, dot C (bit i) f=0
def Invariant (hn : 0<n) (f : Fn n) := ∀ x d,f (rot hn x d)=f x

theorem bitSum (x : Word n) :
    Flux.total (fun i => bit i x) (List.finRange n)=weight x := by
  have t (L : List (Fin n)) :
      Flux.total (fun i => bit i x) L=((L.filter x).length:Int) := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [Flux.total,ih];cases e : x a <;> simp [bit,e] <;> omega
  exact t _

theorem balanced {hn : 0<n} (h : Full C) (l : Layer k f) (r : Invariant hn f)
    (z : Flux.total f C=0) : Balanced C f := by
  let i : Fin n := ⟨0,hn⟩
  have a (j : Fin n) : dot C (bit j) f=dot C (bit i) f := by
    let w := fun x : Word n => rot hn x j.val
    let v := fun x : Word n => rot hn x (n-j.val%n)
    have q : ∀ x,v (w x)=x := fun x => unrot hn x _
    have b : ∀ x,w (v x)=x := by
      intro x;unfold w v;rw [rot_add,Nat.add_comm,←rot_add];exact q x
    have inj : ∀ x y,w x=w y → x=y := fun x y e => (q x).symm.trans ((congrArg v e).trans (q y))
    unfold dot
    rw [←transTotal h w inj (fun x => ⟨_,b x⟩) (fun x => bit i x*f x)]
    apply total_eq;intro x _
    simp [w,r x j.val,bit,rot,i,Nat.mod_eq_of_lt j.isLt]
  have s : Flux.total (fun j => dot C (bit j) f) (List.finRange n)=0 := by
    unfold dot
    rw [totalSwap,←Int.mul_zero (k:Int),←z,←totalMul]
    apply total_eq;intro x _
    have u := bitSum x
    simp only [Int.mul_comm _ (f x),totalMul,u]
    by_cases e : weight x=k
    · rw [e,Int.mul_comm]
    simp [l x e]
  have const (L : List (Fin n)) :
      Flux.total (fun j => dot C (bit j) f) L=(L.length:Int)*dot C (bit i) f := by
    induction L with
    | nil => simp [Flux.total]
    | cons j L ih => rw [Flux.total,ih,a j];simp;grind
  rw [const,List.length_finRange] at s
  intro j;rw [a j]
  exact (Int.mul_eq_zero.mp s).resolve_left (by omega)

theorem bitUp (x : Word n) (i : Fin n) :
    U (bit i) x=((weight x:Int)-1)*bit i x := by
  have d (j : Fin n) : step true j (bit i) x=
      bit i x * bit j x - (if j=i then bit i x else 0) := by
    by_cases h : j=i
    · subst j;cases p : x i <;> simp [bit,step,changeBit,p]
    cases p : x i <;> cases q : x j <;> simp [step,bit,changeBit,h,Ne.symm h,p,q]
  simp only [U,op,d,sub,totalMul,single _ _ _ (indices n),List.mem_finRange,
    if_true,bitSum]
  grind

theorem balancedD (h : Full C) (l : Layer k f) (b : Balanced C f) :
    Balanced C (D f) := by
  intro i
  rw [←adj h,←Int.mul_zero ((k:Int)-1),←b i]
  unfold dot
  rw [←totalMul]
  apply total_eq;intro x _
  rw [bitUp]
  by_cases e : weight x=k
  · rw [e,Int.mul_assoc]
  simp [l x e]

theorem vanish (h : Full C) (l : Layer 1 f) (b : Balanced C f) : f=fun _ => 0 := by
  classical
  funext x
  by_cases e : weight x=1
  · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp e
    have u (y : Word n) (t : weight y=1) (m : y i=true) : y=x := by
      have p := List.mem_filter.mpr ⟨List.mem_finRange i,m⟩
      obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp t
      rw [hj] at p
      have := List.mem_singleton.mp p;subst j
      funext a
      have z : y a=true ↔ x a=true := by
        have eq : a∈(List.finRange n).filter y ↔ a∈(List.finRange n).filter x := by rw [hj,hi]
        simpa using eq
      cases v : x a <;> cases w : y a <;> simp_all
    have m := b i
    unfold dot at m
    rw [permTotal _ (List.perm_cons_erase (h.2 x)),Flux.total] at m
    have v : x i=true := (List.mem_filter.mp (show i ∈ (List.finRange n).filter x by rw [hi];simp)).2
    have d : Flux.total (fun y => bit i y*f y) (C.erase x)=0 := by
      rw [←totalZero (C.erase x)]
      apply total_eq; intro y a
      by_cases t : weight y=1
      · by_cases w : y i=true
        · have eq := u y t w;subst y;exact (h.1.not_mem_erase a).elim
        simp [bit,w]
      simp [l y t]
    rw [d] at m;simpa [bit,v] using m
  exact l _ e
end Spectral

import Degree
open DD Flux BandFlow
namespace Spectral
variable {n : Nat} {C : List (Word n)}
def Full (C : List (Word n)) := C.Nodup ∧ ∀ x, x∈C

theorem cube (hn : 0<n) : ∃ C : List (Word n), Full C := by
  obtain ⟨C,_,nd,m⟩ := distinctReps id ((List.range (2^n)).map (Check.bits n))
  simp only [List.map_id] at nd m
  exact ⟨C,nd,fun x => m (List.mem_map.mpr
    ⟨Check.enc hn x,List.mem_range.mpr (Check.unpack _ _).1,Check.inverse _ _⟩)⟩

abbrev Fn (n : Nat) := Word n → Int
def dot (C : List (Word n)) (f g : Fn n) := Flux.total (fun x => f x*g x) C
def sq (C : List (Word n)) (f : Fn n) := dot C f f
def Layer (k : Nat) (f : Fn n) := ∀ x, weight x ≠ k → f x=0
def step (b : Bool) (i : Fin n) (f : Fn n) : Fn n :=
  fun x => if x i=b then f (changeBit x i) else 0
def op (b : Bool) (f : Fn n) : Fn n :=
  fun x => Flux.total (fun i => step b i f x) (List.finRange n)
abbrev U := @op n true
abbrev D := @op n false

theorem flip2 (x : Word n) (i : Fin n) : changeBit (changeBit x i) i=x := by
  funext j;by_cases t : j=i <;> simp [changeBit,t]

theorem transTotal (h : Full C) (w : Word n → Word n)
    (inj : ∀ x y,w x=w y → x=y) (inv : ∀ x, ∃ y,w y=x) (f : Fn n) :
    Flux.total (fun x => f (w x)) C=Flux.total f C := by
  classical
  have nd := Check.nodupBy (f:=w) h.1 (fun x _ y _ e => inj x y e)
  have p : (C.map w).Perm C := by
    apply List.perm_iff_count.mpr
    intro x
    obtain ⟨y,e⟩ := inv x
    have m : x ∈ C.map w := List.mem_map.mpr ⟨y,h.2 _,e⟩
    rw [nd.count,h.1.count,if_pos m,if_pos (h.2 _)]
  have a (L : List (Word n)) : Flux.total (fun x => f (w x)) L=Flux.total f (L.map w) := by
    induction L <;> simp_all only [List.map_nil,List.map_cons,Flux.total]
  rw [a,permTotal f p]

theorem adjStep (h : Full C) (f g : Fn n) (i : Fin n) :
    dot C (step true i f) g=dot C f (step false i g) := by
  let w := fun x : Word n => changeBit x i
  have j : ∀ x,w (w x)=x := fun x => flip2 x i
  have inj : ∀ x y,w x=w y → x=y := fun x y e => (j x).symm.trans ((congrArg w e).trans (j y))
  unfold dot
  rw [←transTotal h w inj (fun x => ⟨_,j x⟩) (fun x => step true i f x*g x)]
  apply total_eq;intro x _
  have t : (w x) i= !(x i) := by simp [w,changeBit]
  cases p : x i <;> simp only [step,t,p,w,flip2] <;> simp

theorem dotSym (C : List (Word n)) (f g : Fn n) : dot C f g=dot C g f :=
  total_eq _ _ C (fun _ _ => Int.mul_comm _ _)

theorem dotOp (C : List (Word n)) (f g : Fn n) (b : Bool) :
    dot C f (op b g)=Flux.total (fun i => dot C f (step b i g)) (List.finRange n) := by
  unfold dot op
  simp only [←totalMul]
  exact totalSwap C (List.finRange n) (fun x i => f x*step b i g x)

theorem adj (h : Full C) (f g : Fn n) : dot C (U f) g=dot C f (D g) := by
  rw [dotSym,dotOp,dotOp]
  apply total_eq;intro i _
  rw [dotSym,adjStep h]

theorem down {k : Nat} {f : Fn n} (l : Layer (k+1) f) : Layer k (D f) := by
  intro x ne
  rw [D,op,←totalZero (List.finRange n)]
  apply total_eq; intro i _
  unfold step;split
  · rename_i m;have := (changeWeight x i).2 m;exact l _ (by omega)
  rfl

theorem sub {V : Type} (p q : V → Int) (A : List V) :
    Flux.total (fun x => p x-q x) A=Flux.total p A-Flux.total q A := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [Flux.total,Flux.total,Flux.total,ih];omega

theorem stepOp (f : Fn n) (b c : Bool) (x : Word n) (i : Fin n) :
    step b i (op c f) x=Flux.total (fun j => step b i (step c j f) x) (List.finRange n) := by
  by_cases h : x i=b <;> simp [step,op,h,totalZero]

theorem entry (x : Word n) (i j : Fin n) (f : Fn n) :
    step false i (step true j f) x-step true j (step false i f) x =
    if j=i then (if x i then -(f x) else f x) else 0 := by
  by_cases e : j=i
  · subst j
    have h : changeBit x i i= !(x i) := by simp [changeBit]
    cases v : x i <;> simp [step,h,v,flip2]
  have a : changeBit x i j=x j := by simp [changeBit,e]
  have b : changeBit x j i=x i := by simp [changeBit,Ne.symm e]
  have w : changeBit (changeBit x i) j=changeBit (changeBit x j) i := by
    funext t;by_cases p : t=i
    · subst t;simp [changeBit,Ne.symm e]
    simp [changeBit,p]
  cases v : x i <;> cases u : x j <;> simp [step,e,a,b,w,v,u]

theorem single (i : Fin n) (z : Int) (L : List (Fin n)) (nd : L.Nodup) :
    Flux.total (fun j => if j=i then z else 0) L=if i∈L then z else 0 := by
  induction L with
  | nil => simp [Flux.total]
  | cons a L ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp nd
    rw [Flux.total,ih h]
    by_cases e : a=i
    · subst a;simp [m]
    simp [e,Ne.symm e]

theorem comm (f : Fn n) (x : Word n) :
    D (U f) x-U (D f) x=((n:Int)-2*weight x)*f x := by
  let I := List.finRange n
  have h : U (D f) x=Flux.total (fun i => Flux.total
      (fun j => step true j (step false i f) x) I) I := by
    rw [←totalSwap]
    exact total_eq _ _ I (fun j _ => stepOp f true false x j)
  have t (L : List (Fin n)) :
      Flux.total (fun i => if x i then -(f x) else f x) L=
      ((L.length:Int)-2*(L.filter x).length)*f x := by
    induction L with
    | nil => simp [Flux.total]
    | cons a L ih =>
      rw [Flux.total,ih];cases e : x a <;> simp [e] <;> grind
  rw [h,show D (U f) x=Flux.total (fun i => step false i (U f) x) I from rfl,←sub]
  have b := t I
  simp only [I,List.length_finRange] at b
  rw [show ((n:Int)-2*weight x)*f x=_ from b.symm]
  apply total_eq;intro i _
  rw [stepOp,←sub]
  simp only [entry]
  rw [single _ _ _ (indices n),if_pos (List.mem_finRange _)]

theorem norm {k : Nat} {f : Fn n} (h : Full C) (l : Layer k f) :
    sq C (U f)-sq C (D f)=((n:Int)-2*k)*sq C f := by
  unfold sq
  rw [adj h,←adj h (D f) f,dotSym C (U (D f)) f]
  unfold dot
  rw [←sub,←totalMul]
  apply total_eq;intro x _
  have u := comm f x
  by_cases e : weight x=k
  · rw [e] at u
    rw [←Int.mul_sub,u];grind
  simp [l x e]
end Spectral

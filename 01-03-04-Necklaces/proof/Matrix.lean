import Radial
open Flux
namespace BandFlow
variable {V : Type} {A B : List V} {D : Nat} {w : V → V → Nat}

theorem total_eq (p q : V → Int) (A : List V) (h : ∀ x ∈ A, p x=q x) :
    total p A=total q A := by
  induction A with
  | nil => rfl
  | cons x A ih => rw [total,total,h _ List.mem_cons_self,ih (fun z g => h z (List.mem_cons_of_mem _ g))]

theorem totalZero (A : List V) : total (fun _ => (0:Int)) A=0 := by
  induction A <;> simp_all [total]

theorem totalAdd (p q : V → Int) (A : List V) :
    total (fun x => p x + q x) A = total p A + total q A := by
  induction A with
  | nil => simp [total]
  | cons x A ih => rw [total,total,total,ih];omega

theorem totalMul (a : Int) (p : V → Int) (A : List V) :
    total (fun x => a * p x) A = a * total p A := by
  induction A with
  | nil => simp [total]
  | cons x A ih => rw [total,total,ih,Int.mul_add]

theorem totalSwap {U : Type} (A : List V) (B : List U) (f : V → U → Int) :
    total (fun x => total (f x) B) A = total (fun y => total (fun x => f x y) A) B := by
  induction A with
  | nil => simp only [total,totalZero]
  | cons a A ih =>
    simp only [total,ih,totalAdd]

def box (A B : List V) (w : V → V → Nat) : List (Cell V) :=
  A.flatMap (fun x => B.map (fun y => ((x,y),2*(w x y:Int))))

theorem memBox {e : Cell V} : e ∈ box A B w ↔
    e.1.1 ∈ A ∧ e.1.2 ∈ B ∧ e.2=2*(w e.1.1 e.1.2:Int) := by
  obtain ⟨⟨x,y⟩,t⟩ := e
  simp only [box,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,b,k,⟨rfl,rfl⟩,rfl⟩;exact ⟨h,k,rfl⟩
  · rintro ⟨h,k,rfl⟩; exact ⟨_,h,_,k,⟨rfl,rfl⟩,rfl⟩

theorem stripND (na : A.Nodup) (nb : B.Nodup) : (strip (box A B w)).Nodup := by
  induction A with
  | nil => simp [box,strip]
  | cons a A ih =>
    obtain ⟨ha,n⟩ := List.nodup_cons.mp na
    change (strip ((B.map (fun y => ((a,y),2*(w a y:Int))))++box A B w)).Nodup
    rw [strip,List.map_append,List.map_map,List.nodup_append]
    refine ⟨Check.nodupBy nb (by simp),ih n,?_⟩
    intro e m f t eq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp t
    have h : a=g.1.1 := congrArg Prod.fst eq
    exact ha (h.symm ▸ (memBox.mp u).1)

theorem costAppend (p : V → Int) (K L : List (Cell V)) :
    cost p (K++L)=cost p K + cost p L := by
  induction K with
  | nil => simp [cost]
  | cons e l ih => simp [cost,ih,Int.add_assoc]

theorem boxCost (p : V → Int) :
    cost p (box A B w)=
      2*(total (fun x => p x * total (fun y => (w x y:Int)) B) A -
         total (fun y => p y * total (fun x => (w x y:Int)) A) B) := by
  induction A with
  | nil => simp [box,cost,total,totalZero]
  | cons a A ih =>
    let row (b : V) : Cell V := ((a,b),2*(w a b:Int))
    have e : cost p (B.map row)=
        2*(p a * total (fun y => (w a y:Int)) B - total (fun y => p y * (w a y:Int)) B) := by
      clear ih
      induction B with
      | nil => simp [cost,total]
      | cons b B ih =>
        rw [List.map_cons,cost,ih,total,total]
        simp only [Int.mul_sub,Int.mul_add,Int.mul_assoc]
        rw [Int.mul_comm (w a b:Int) (p a),Int.mul_comm (w a b:Int) (p b)]
        omega
    change cost p (B.map row ++ box A B w)=_
    rw [costAppend,e,ih]
    simp only [total,Int.mul_add,totalAdd]
    omega

def active (l : List (Cell V)) := l.filter (fun e => decide (0<e.2))

theorem activeCost (p : V → Int) (L : List (Cell V)) (h : ∀ e ∈ L, 0≤e.2) :
    cost p (active L)=cost p L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    have z := h e List.mem_cons_self
    have eq := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    unfold active at eq ⊢
    rw [List.filter_cons]
    by_cases g : 0<e.2
    · simp [g,cost,eq]
    have q : e.2=0 := by omega
    obtain ⟨⟨x,y⟩,t⟩ := e
    change t=0 at q
    subst t
    simp [cost,eq]


theorem matrixThrough {G : V → V → Prop} {a b : V}
    (ns : (A++B).Nodup) (hd : 0<D)
    (rows : ∀ x ∈ A, total (fun y => (w x y:Int)) B = (D:Int))
    (cols : ∀ y ∈ B, total (fun x => (w x y:Int)) A = (D:Int))
    (cap : ∀ x ∈ A, ∀ y ∈ B, 2*w x y ≤ D)
    (edge : ∀ x ∈ A, ∀ y ∈ B, 0<w x y → G x y)
    (ma : a∈A) (mb : b∈B) (pos : 0<w a b) :
    ∃ F, (a,b) ∈ F ∧ Factor A B G F := by
  let L := box A B w
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp ns
  have ok (e : Cell V) (m : e ∈ L) : 0≤e.2 ∧ e.2≤(D:Int) := by
    obtain ⟨i,j,k⟩ := memBox.mp m
    have := cap _ i _ j
    omega
  have info : ∀ e ∈ strip (active L), e.1∈A ∧ e.2∈B ∧ G e.1 e.2 := by
    intro e m
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,z⟩ := List.mem_filter.mp v
    have p := of_decide_eq_true z
    obtain ⟨i,j,k⟩ := memBox.mp t
    exact ⟨i,j,edge _ i _ j (by omega)⟩
  have sub : (active L).Sublist L := List.filter_sublist
  have nod : (strip (active L)).Nodup := (sub.map Prod.fst).nodup (stripND na nb)
  have dem : Demand A B (D:Int) (active L) := by
    intro p
    rw [activeCost _ L (fun e m => (ok e m).1)]
    unfold L
    rw [boxCost,total_eq _ (fun x => (D:Int)*p x) A (by
      intro x m;rw [rows _ m,Int.mul_comm]),total_eq _ (fun y => (D:Int)*p y) B (by
      intro y m;rw [cols _ m,Int.mul_comm]),totalMul,totalMul,←Int.mul_sub]
    ac_rfl
  let t : Cell V := ((a,b),2*(w a b:Int))
  have p : 0<t.2 := by simp only [t];omega
  have tm : t ∈ active L := List.mem_filter.mpr
    ⟨memBox.mpr ⟨ma,mb,rfl⟩,decide_eq_true p⟩
  obtain ⟨F,u,h,v,l,r⟩ := through (by omega : (0:Int)<D) (fun x m k => dis x m x k rfl)
    (fun e m => ok e (sub.subset m)) nod
    (fun e m => ⟨(info e m).1,(info e m).2.1⟩) dem tm p
  exact ⟨F,u,v,l,r,fun e m => (info _ (h m)).2.2⟩
end BandFlow

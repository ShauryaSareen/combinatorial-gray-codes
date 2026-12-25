import Wheel

/-! Digit sums and orbit cardinalities via finite lists. The mark of a set writes
one fixed digit there and zero elsewhere. Every position orbit has size G.h. -/
namespace W1
open Classical
noncomputable section
variable {n : Nat}
def wt (x : W n) := ((List.finRange n).map x).sum
def mark (A : Fin n → Prop) (q : Nat) : W n := fun i => if A i then q else 0
def size (A : Fin n → Prop) := wt (mark A 1)
theorem nd (n) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,List.pairwise_map.mpr (ih.imp (fun h e => h (Fin.succ_inj.mp e)))⟩
    simp; intro x e; have := congrArg Fin.val e; simp at this

theorem sum_const {I : Type} (l : List I) (q : Nat) :
    (l.map (fun _ => q)).sum=l.length*q := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem wtK (q : Nat) : wt (n:=n) (K q)=n*q := by
  unfold wt K
  rw [sum_const,List.length_finRange]

theorem wtAdd (x y : W n) : wt (fun i => x i+y i)=wt x+wt y := by
  unfold wt
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem wtMono {x y : W n} (h : ∀ i, x i ≤ y i) (i) (t : x i < y i) : wt x < wt y := by
  unfold wt
  suffices s : ∀ l : List (Fin n), (l.map x).sum + (if i ∈ l then 1 else 0) ≤ (l.map y).sum by
    simpa [Nat.succ_le_iff] using s (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    have := h j
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases e : i=j
    · subst j; simp only [true_or,eq_self,ite_true]; omega
    simp only [e,false_or]
    omega

theorem sizeLt {A B : Fin n → Prop} (h : ∀ i, A i → B i) (i) (a : ¬A i) (b : B i) :
    size A < size B := by
  refine wtMono (fun j => ?_) i (by simp [mark,a,b])
  by_cases t : A j
  · simp [mark,t,h _ t]
  simp [mark,t]

theorem wtMark (A : Fin n → Prop) (q) : wt (mark A q)=size A*q := by
  unfold size wt
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
    by_cases h : A i <;> simp [mark,h]

theorem countND {l : List (Fin n)} (h : l.Nodup) (i) :
    l.count i=if i∈l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases e : i=j
    · subst j; simp [a,ih b]
    simp [e,Ne.symm e,ih b]

theorem sizeList {A : Fin n → Prop} {l : List (Fin n)} (h : l.Nodup) (t : ∀ i, i∈l ↔ A i) :
    size A=l.length := by
  let s := (List.finRange n).filter (fun i => decide (A i))
  have d : s.Nodup := (nd n).sublist (List.filter_sublist)
  have g : s.Perm l := List.perm_iff_count.mpr (fun i => by
    rw [countND d,countND h];simp [s,t])
  rw [←g.length_eq]
  unfold size wt s
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases e : A i <;> simp [mark,e,Nat.add_comm]

theorem wtUp {x y : W n} (h : Up x y) : wt y=wt x+1 := by
  obtain ⟨i,e,t⟩ := h
  have g : y=fun j => x j+mark (fun j => i=j) 1 j := by
    funext j
    by_cases l : j=i
    · simp [l,mark,e]
    simp [mark,Ne.symm l,t _ l]
  rw [g,wtAdd,wtMark,sizeList (l:=[i]) (by simp) (by simp [eq_comm])]
  simp

theorem wtStep {x y : W n} (h : Step x y) : wt x%2≠wt y%2 := by
  rcases h with e|e <;> have := wtUp e <;> omega

theorem Wheel.sz (G : Wheel n) (i) : size (G.Orb i)=G.h := by
  let f := fun j : Fin G.h => G.p j.val i
  have h : ((List.finRange G.h).map f).Nodup := by
    refine List.pairwise_map.mpr ((nd G.h).imp ?_)
    intro a b ne e
    apply ne;apply Fin.ext
    simpa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using (G.free _ _ i).mp e
  rw [sizeList h,List.length_map,List.length_finRange]
  intro j
  constructor
  · intro e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    exact ⟨a.val,rfl⟩
  rintro ⟨a,rfl⟩
  exact List.mem_map.mpr ⟨⟨a%G.h,Nat.mod_lt a G.pos⟩,List.mem_finRange _,(G.free (a%G.h) a i).mpr (Nat.mod_mod _ _)⟩
end
end W1

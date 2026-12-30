import Std
namespace Subcube
variable {I : Type} [DecidableEq I] {a : Nat}
abbrev Row (I : Type) (a : Nat) := I → Fin a
def Free (x : Row I a) (L : List I) (y : Row I a) := ∀ i, i ∉ L → x i = y i
def Edit (x y : Row I a) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

/-- A walk specified by its endpoints, number of visited rows and two
predicates. Every row is allowed. Every required row is visited. -/
inductive Tour (ok : Row I a → Prop) :
    Row I a → Row I a → Nat → (Row I a → Prop) → Prop
 | one {x p} : ok x → (∀ y, p y → y=x) → Tour ok x x 1 p
 | join {x y z t m n p q r} : Tour ok x y m p → Edit y z → Tour ok z t n q →
    (∀ v, r v → p v ∨ q v) → Tour ok x t (m+n) r

def put (x : Row I a) (i : I) (b : Fin a) : Row I a := fun j => if i=j then b else x j

theorem layers (ok : Row I a → Prop) (i : I) (L : List I) (fresh : i ∉ L)
    (ih : ∀ x, (∀ y, Free x L y → ok y) → ∃ z, Free x L z ∧ Tour ok x z (a^L.length) (Free x L))
    (l : List (Fin a)) (nd : l.Nodup)
    (x : Row I a) (valid : ∀ y, Free x (i::L) y → ok y) (out : x i ∉ l) :
    ∃ z, Free x (i::L) z ∧ Tour ok x z ((l.length+1)*a^L.length)
      (fun y => Free x (i::L) y ∧ (y i = x i ∨ y i ∈ l)) := by
  have init (y) (h : Free x L y) : Free x (i::L) y :=
    fun j hj => h j (fun m => hj (List.mem_cons_of_mem _ m))
  obtain ⟨y,rel,t⟩ := ih x (fun v h => valid v (init _ h))
  have fixy := rel i fresh
  induction l generalizing x y with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul,List.not_mem_nil,or_false]
    have eq : (fun z => Free x (i::L) z ∧ z i = x i) = Free x L := by
      funext z
      apply propext
      constructor
      · intro h j hj
        by_cases e : j = i
        · rw [e,h.2]
        · exact h.1 j (by simp [e,hj])
      · intro h;exact ⟨init z h,(h i fresh).symm⟩
    rw [eq]
    exact ⟨y,init _ rel,t⟩
  | cons c l step =>
    let u := put y i c
    have ui : u i = c := by simp [u,put]
    have uv (v : Row I a) : Free x (i::L) v ↔ Free u (i::L) v := by
      have e (j) (hj : j ∉ i::L) : x j = u j := by
        rw [init y rel j hj]
        have ne : i ≠ j := fun e => hj (by simp [e])
        simp [u,put,ne]
      exact ⟨fun h j hj => (e j hj).symm.trans (h j hj),fun h j hj => (e j hj).trans (h j hj)⟩
    have edge : Edit y u := by
      refine ⟨i,?_,?_⟩
      · rw [← fixy,ui]
        exact fun e => out (by simp [e])
      · intro j ne; simp [u,put,Ne.symm ne]
    have good := fun v h => valid v ((uv v).mpr h)
    have start (z) (h : Free u L z) : Free u (i::L) z :=
      fun j hj => h j (fun m => hj (List.mem_cons_of_mem _ m))
    obtain ⟨w,b,f⟩ := ih u (fun v h => good v (start _ h))
    obtain ⟨z,r,g⟩ := step (List.nodup_cons.mp nd).2 u good
      (by rw [ui];exact (List.nodup_cons.mp nd).1) start w b f (b i fresh)
    refine ⟨z,(uv _).mpr r,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Tour.join t edge g
    rintro v ⟨h,hh⟩
    rcases hh with eq|mem
    · left
      intro j hj
      by_cases e : j = i
      · rw [e,eq]
      · exact h j (by simp [e,hj])
    · exact .inr ⟨(uv _).mp h,by rw [ui];exact List.mem_cons.mp mem⟩

theorem distinct (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · simp;intro x e;have u := congrArg Fin.val e;simp at u
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun {i j} ne e => ne (Fin.succ_inj.mp e)) ih

theorem gray (ok : Row I a → Prop) (L : List I) (nd : L.Nodup)
    (x : Row I a) (valid : ∀ y, Free x L y → ok y) :
    ∃ z, Free x L z ∧ Tour ok x z (a^L.length) (Free x L) := by
  induction L generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero]
    exact ⟨x,fun _ _ => rfl,Tour.one (valid x fun _ _ => rfl)
      (fun y h => funext fun i => (h i (by simp)).symm)⟩
  | cons i L ih =>
    let l := (List.finRange a).erase (x i)
    have d : (List.finRange a).Nodup := distinct a
    have m : x i ∈ List.finRange a := by simp
    have len : l.length + 1 = a := by
      have e := List.length_erase_of_mem m
      have := (x i).isLt
      simp only [l,e,List.length_finRange];omega
    obtain ⟨z,r,g⟩ := layers ok i L (List.nodup_cons.mp nd).1
      (ih (List.nodup_cons.mp nd).2) l (d.erase _) x valid (d.not_mem_erase)
    have eq : (fun y => Free x (i::L) y ∧ (y i = x i ∨ y i ∈ l)) = Free x (i::L) := by
      funext y
      apply propext
      refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      by_cases e : y i = x i
      · exact .inl e
      · right; simp [l,List.mem_erase_of_ne e]
    rw [len,eq,Nat.mul_comm,← Nat.pow_succ] at g
    exact ⟨z,r,g⟩
end Subcube
#print axioms Subcube.gray

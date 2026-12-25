import Neck
namespace Gray06D

/-- Concatenate two walks at their common endpoint. -/
theorem walk_cons {x y : Nat} {R : List Nat} :
    Walk (x::y::R) ↔ oneFlip x y = true ∧ Walk (y::R) := by
  unfold Walk steps
  simp only [List.tail_cons,List.zip_cons_cons,List.forall_mem_cons]

theorem walk_join {L : List Nat} {x : Nat} {R : List Nat}
    (h : Walk (L ++ [x])) (k : Walk (x::R)) : Walk (L ++ x::R) := by
  induction L with
  | nil => exact k
  | cons y ys ih =>
    cases ys with
    | nil => exact walk_cons.mpr ⟨(walk_cons.mp h).1,k⟩
    | cons z zs => exact walk_cons.mpr ⟨(walk_cons.mp h).1,ih (walk_cons.mp h).2⟩

theorem walk_map {f : Nat → Nat}
    (hf : ∀ x y, oneFlip x y = true → oneFlip (f x) (f y) = true)
    {L : List Nat} (h : Walk L) : Walk (L.map f) := by
  induction L with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil => simp [Walk,steps]
    | cons y ys => exact walk_cons.mpr ⟨hf _ _ (walk_cons.mp h).1,ih (walk_cons.mp h).2⟩

/-- n consecutive rotated copies of B. r i x means shift x by i. -/
def develop (r : Nat → Nat → Nat) (B : List Nat) (n : Nat) : List Nat :=
  (List.range n).flatMap fun i => B.map (r i)

theorem develop_succ (r B n) :
    develop r B (n+1) = develop r B n ++ B.map (r n) := by
  simp [develop,List.range_succ]

theorem develop_length (r B n) : (develop r B n).length = n * B.length := by
  induction n with
  | zero => simp [develop]
  | succ n ih => simp [develop_succ,ih,Nat.succ_mul]

theorem develop_mem {r B n x} :
    x ∈ develop r B n ↔ ∃ i < n, ∃ y ∈ B, r i y = x := by
  simp [develop,List.mem_flatMap,List.mem_map]

theorem develop_walk {r : Nat → Nat → Nat} {x : Nat} {L : List Nat}
    (adj : ∀ i u v, oneFlip u v = true → oneFlip (r i u) (r i v) = true)
    (succ : ∀ i, r i (r 1 x) = r (i+1) x)
    (h : Walk ((x::L) ++ [r 1 x])) (n : Nat) :
    Walk (develop r (x::L) n ++ [r n x]) := by
  induction n with
  | zero => simp [Walk,steps,develop]
  | succ n ih =>
    have H := walk_map (adj n) h
    rw [List.map_append,List.map_singleton,succ] at H
    rw [develop_succ,List.append_assoc]
    exact walk_join ih H

theorem develop_nodup {r : Nat → Nat → Nat} {B : List Nat} {n : Nat}
    (nd : B.Nodup)
    (unique : ∀ i < n, ∀ j < n, ∀ x ∈ B, ∀ y ∈ B, r i x = r j y → i = j ∧ x = y) :
    (develop r B n).Nodup := by
  unfold develop List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    apply List.pairwise_map.mpr
    have hi' := List.mem_range.mp hi
    exact List.Pairwise.imp_of_mem (fun hx hy hxy eq =>
      hxy (unique i hi' i hi' _ hx _ hy eq).2) nd
  · apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=n))
    intro i j hi hj hne u hu v hv he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact hne (unique i (List.mem_range.mp hi) j (List.mem_range.mp hj) x hx y hy he).1

/-- The raw Gray cycle property, formulated independently of orbits. -/
def RawCycle (V : Nat → Prop) (R : List Nat) : Prop :=
  R ≠ [] ∧ R.Nodup ∧ (∀ x, x ∈ R ↔ V x) ∧ Walk (loop R)

theorem develop_head {r : Nat → Nat → Nat} (x : Nat) (L : List Nat) {n : Nat}
    (hn : 0 < n) : ∃ U, develop r (x::L) n = r 0 x :: U := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show n+1 = 1+n by omega]
    simp [develop,List.range_add]

theorem generator_lift {r : Nat → Nat → Nat} {V : Nat → Prop}
    {n x : Nat} {L : List Nat} (hn : 0 < n)
    (adj : ∀ i u v, oneFlip u v = true → oneFlip (r i u) (r i v) = true)
    (succ : ∀ i, r i (r 1 x) = r (i+1) x)
    (period : r n x = r 0 x)
    (traversal : Walk ((x::L) ++ [r 1 x]))
    (nd : (x::L).Nodup)
    (unique : ∀ i < n, ∀ j < n, ∀ u ∈ x::L, ∀ v ∈ x::L, r i u = r j v → i = j ∧ u = v)
    (covers : ∀ y, V y ↔ ∃ i < n, ∃ u ∈ x::L, r i u = y) :
    RawCycle V (develop r (x::L) n) := by
  obtain ⟨U,eq⟩ := develop_head (r:=r) x L hn
  refine ⟨by simp [eq],develop_nodup nd unique,fun y => develop_mem.trans (covers y).symm,?_⟩
  have h := develop_walk adj succ traversal n
  rw [period,eq] at h
  rw [eq]
  exact h
end Gray06D

import Std
namespace SparseGraph
variable {V : Type} [DecidableEq V]
abbrev Paint (V : Type) := V → Bool
def recolor (R : Paint V) (v : V) (c : Bool) : Paint V :=
  fun u => if u = v then c else R u
def tally (xs : List V) (f : V → Nat) := (xs.map f).sum
def bit (b : Bool) : Nat := if b then 1 else 0
def count (R : Paint V) (xs : List V) := tally xs (fun v => bit (R v))
def incident (v : V) (edges : List (V × V)) : List V :=
  edges.filterMap fun (x,y) => if x = v then some y else if y = v then some x else none
def mono (E : List (V × V)) (R : Paint V) :=
  (E.map fun e => bit (R e.1 == R e.2)).sum
def w (d : Nat) := max 4 (d-4)
def cost (E : List (V × V)) (xs : List V) (R : Paint V) :=
  mono E R + tally xs (fun v => bit (R v) * w (incident v E).length)

theorem delta (xs : List V) (v : V) (c : Bool) (R : Paint V) (f : V → Nat)
    (nd : xs.Nodup) (hv : v ∈ xs) :
    tally xs (fun x => bit (recolor R v c x) * f x) + bit (R v) * f v =
    tally xs (fun x => bit (R x) * f x) + bit c * f v := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  have aux (s : List V) (hs : v ∉ s) :
      s.map (fun x => bit (recolor R v c x) * f x) = s.map (fun x => bit (R x) * f x) := by
    apply List.map_congr_left
    intro x hx
    have : x ≠ v := fun eq => hs (eq ▸ hx)
    simp [recolor,this]
  rw [List.nodup_append] at nd
  have hl : v ∉ l := fun h => nd.2.2 v h v (by simp) rfl
  have hr := (List.nodup_cons.mp nd.2.1).1
  simp only [tally,List.map_append,List.map_cons, List.sum_append_nat,List.sum_cons,aux l hl,aux r hr]
  simp only [recolor,if_true]
  omega

theorem flip (v : V) (R : Paint V) (E : List (V × V))
    (simple : ∀ e ∈ E, e.1 ≠ e.2) :
    mono E (recolor R v (!R v)) + 2 * count (fun x => R x == R v) (incident v E) =
    mono E R + (incident v E).length := by
  induction E with
  | nil => simp [mono,incident,count,tally]
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    have ne : x ≠ y := simple (x,y) (by simp)
    specialize ih (fun e h => simple e (by simp [h]))
    unfold mono count tally incident at *
    by_cases hx : x = v
    · subst x
      have localEq : bit ((!R v) == R y) + 2 * bit (R y == R v) = bit (R v == R y) + 1 := by
        cases R v <;> cases R y <;> decide
      simp only [List.filterMap_cons,List.map_cons,List.sum_cons,if_true,List.length_cons]
      simp only [recolor,if_true,if_neg (Ne.symm ne)] at *
      omega
    · by_cases hy : y = v
      · subst y
        have localEq : bit (R x == (!R v)) + 2 * bit (R x == R v) = bit (R x == R v) + 1 := by
          cases R v <;> cases R x <;> decide
        simp only [List.filterMap_cons,List.map_cons,List.sum_cons,if_neg hx,if_true,List.length_cons]
        simp only [recolor,if_neg hx,if_true] at *
        omega
      · simp only [List.filterMap_cons,List.map_cons,List.sum_cons,if_neg hx,if_neg hy]
        simp only [recolor,if_neg hx,if_neg hy] at *
        omega

theorem minimize {A : Type} (f : A → Nat) (P : A → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ n, ∀ z, P z → f z = n → ∃ a, P a ∧ ∀ b, P b → f a ≤ f b from this _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hz e
    by_cases b : ∃ y, P y ∧ f y < n
    · obtain ⟨y,hy,lt⟩ := b
      exact ih _ lt y hy rfl
    · exact ⟨z,hz,fun y hy => by rw [e];exact Nat.le_of_not_gt fun h => b ⟨y,hy,h⟩⟩

def Valid (E : List (V × V)) (xs : List V) (R : Paint V) :=
  ∀ v ∈ xs, let ns := incident v E
            if R v then count R ns ≤ 1 else count (fun u => !R u) ns ≤ 5+(ns.length-7)

theorem partition (E : List (V × V)) (xs : List V) (nd : xs.Nodup)
    (simple : ∀ e ∈ E, e.1 ≠ e.2) : ∃ R, Valid E xs R := by
  let f := cost E xs
  obtain ⟨b,_,best⟩ := minimize f (fun _ => True) ⟨fun _ => false,trivial⟩
  obtain ⟨R,eq,tie⟩ := minimize (fun r => count r xs) (fun r => f r = f b) ⟨b,rfl⟩
  refine ⟨R,?_⟩
  intro v hv
  let T := recolor R v (!R v)
  have a := best T trivial
  have strict : R v = true → f R < f T := by
    intro h
    have less := delta xs v (!R v) R (fun _ => 1) nd hv
    simp only [Nat.mul_one, show bit (R v) = 1 by simp [bit,h],
      show bit (!R v) = 0 by simp [bit,h]] at less
    change count T xs + 1 = count R xs + 0 at less
    by_cases e : f T = f b
    · have := tie T e
      change count R xs ≤ count T xs at this
      omega
    · omega
  have weak : f R ≤ f T := by omega
  have diff := delta xs v (!R v) R (fun u => w (incident u E).length) nd hv
  have edge := flip v R E simple
  unfold f cost T at strict weak
  have bound : (incident v E).length ≤ w (incident v E).length + 4 := by unfold w;omega
  dsimp only
  cases h : R v with
  | true =>
    specialize strict h
    rw [h] at diff edge strict
    simp only [Bool.not_true,beq_true,if_true, show bit false = 0 by rfl, show bit true = 1 by rfl, Nat.zero_mul,Nat.one_mul] at diff edge strict ⊢
    change count (fun x => R x) (incident v E) ≤ 1
    omega
  | false =>
    rw [h] at diff edge weak
    simp only [Bool.not_false, show ∀ y : Bool, (y == false) = !y from by decide, Bool.false_eq_true, if_false, show bit false = 0 by rfl, show bit true = 1 by rfl, Nat.zero_mul,Nat.one_mul] at diff edge weak ⊢
    unfold w at *
    omega
end SparseGraph
#print axioms SparseGraph.partition

namespace SparseGraph
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
theorem opposite (R : Paint V) (L : List V) :
    count R L + count (fun x => !R x) L = L.length := by
  unfold count tally
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    cases R a <;> simp only [bit, Bool.not_true, Bool.not_false,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem incident_iff (x v : V) (E : List (V × V)) :
    x ∈ incident v E ↔ (v,x) ∈ E ∨ (x,v) ∈ E := by
  induction E with
  | nil => simp [incident]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    unfold incident at *
    simp only [List.filterMap_cons,List.mem_cons,Prod.mk.injEq]
    split <;> simp only [List.mem_cons,ih] <;> try split
    all_goals try simp only [List.mem_cons,ih] <;> grind
    all_goals grind

omit [DecidableEq V] in
theorem pos (R : Paint V) (L : List V) :
    0 < count R L ↔ ∃ u ∈ L, R u = true := by
  unfold count tally
  induction L with
  | nil => simp
  | cons a l ih =>
    cases h : R a <;> simp [bit,h] at * <;> grind

theorem partitionDominating (E : List (V × V)) (xs : List V) (nd : xs.Nodup)
    (simple : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ R, Valid E xs R ∧ ∀ x ∈ xs, R x = false → ∃ u ∈ incident x E, R u = true := by
  obtain ⟨R,ok,top⟩ := minimize (fun r => count (fun x => !r x) xs)
    (Valid E xs) (partition E xs nd simple)
  refine ⟨R,ok,?_⟩
  intro v hv outside
  apply Classical.byContradiction
  intro missing
  let S := recolor R v true
  have aux (L : List V) (no : v ∉ L) : count S L = count R L := by
    unfold count tally
    congr 1
    apply List.map_congr_left
    intro y hy
    have : y ≠ v := fun e => no (e ▸ hy)
    simp [S,recolor,this]
  have okS : Valid E xs S := by
    intro x hx
    dsimp only
    have old := ok x hx
    dsimp only at old
    by_cases eq : x = v
    · subst x
      have no : v ∉ incident v E := by
        rw [incident_iff]
        exact fun h => simple (v,v) (h.elim id id) rfl
      have h : ¬ 0 < count R (incident v E) := fun p => missing ((pos R _).mp p)
      rw [aux _ no, show S v = true by simp [S,recolor]]
      simp only [if_true]
      omega
    · rw [show S x = R x by simp [S,recolor,eq]]
      cases h : R x with
      | true =>
        have no : v ∉ incident x E := by
          intro hvx
          exact missing ⟨x, (incident_iff x v E).mpr ((incident_iff v x E).mp hvx).symm,h⟩
        rw [aux _ no]
        simpa [h] using old
      | false =>
        have monotone (L : List V) : count R L ≤ count S L := by
          unfold count tally
          induction L with
          | nil => exact Nat.le_refl _
          | cons a l ih =>
            simp only [List.map_cons,List.sum_cons]
            apply Nat.add_le_add _ ih
            by_cases e : a = v
            · simp [S,recolor,e,outside,bit]
            · simp [S,recolor,e]
        simp only [h,Bool.false_eq_true,if_false] at old
        simp only [Bool.false_eq_true,if_false]
        have a := opposite R (incident x E)
        have b := opposite S (incident x E)
        have c := monotone (incident x E)
        omega
  have a := top S okS
  have b := delta xs v true R (fun _ => 1) nd hv
  simp only [Nat.mul_one,show bit (R v) = 0 by simp [bit,outside],show bit true = 1 by rfl] at b
  change count S xs + 0 = count R xs + 1 at b
  have c := opposite R xs
  have d := opposite S xs
  omega
end SparseGraph
#print axioms SparseGraph.partitionDominating

namespace SparseGraph
variable {V : Type}
theorem addSum (xs : List V) (f g : V → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  unfold tally
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons];omega

theorem zeros (l : List V) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l <;> simp [*]

theorem exchange (xs ys : List V) (f : V → V → Nat) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [tally,List.map_nil,List.sum_nil]
    exact (zeros ys).symm
  | cons a xs ih =>
    change tally ys (f a) + tally xs (fun x => tally ys (f x)) =
      tally ys (fun y => f a y + tally xs (fun x => f x y))
    rw [addSum,ih]

theorem sumMonotone (xs : List V) (f g : V → Nat) (h : ∀ v ∈ xs, f v ≤ g v) :
    tally xs f ≤ tally xs g := by
  unfold tally
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

variable [DecidableEq V]
omit [DecidableEq V] in
theorem small (xs ys : List V) (nd : xs.Nodup) (sub : ∀ v ∈ xs, v ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have m := sub x (by simp)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem m
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    have aux : ∀ v ∈ xs, v ∈ l ++ r := by
      intro v hv
      have := sub v (by simp [hv])
      simp only [List.mem_append,List.mem_cons] at *
      grind
    have z := ih _ nd aux
    simp only [List.length_append,List.length_cons] at *
    omega

theorem boundedCount (xs ys : List V) (nd : xs.Nodup) :
    count (fun x => decide (x ∈ ys)) xs ≤ ys.length := by
  have e : count (fun x => decide (x ∈ ys)) xs =
      (xs.filter (fun x => decide (x ∈ ys))).length := by
    clear nd
    induction xs with
    | nil => rfl
    | cons a l ih =>
      change bit (decide (a ∈ ys)) + count _ l = _
      rw [ih,List.filter_cons]
      by_cases h : a ∈ ys <;> simp [h,bit,Nat.add_comm]
  rw [e]
  exact small _ _ (nd.filter _) (fun x hx => by simpa using (List.mem_filter.mp hx).2)

/-- Finite edge-list version of the partition lemma. The size estimate is
cross-multiplied, so no rounding or real arithmetic is involved. -/
theorem largePart (E : List (V × V)) (xs : List V) (nd : xs.Nodup)
    (simple : ∀ e ∈ E, e.1 ≠ e.2) (full : ∀ x, x ∈ xs)
    (D : Nat) (bound : ∀ u, (incident u E).length ≤ D) :
    ∃ R, Valid E xs R ∧ xs.length ≤ (D+1)*count R xs := by
  obtain ⟨R,hR,dom⟩ := partitionDominating E xs nd simple
  refine ⟨R,hR,?_⟩
  let f := fun v u => bit (R u && decide (v ∈ incident u E))
  have lower (v) (hv : v ∈ xs) : bit (!R v) ≤ tally xs (f v) := by
    cases e : R v with
    | true => simp [bit]
    | false =>
      obtain ⟨u,mem,yes⟩ := dom v hv e
      have le : v ∈ incident u E := (incident_iff _ _ _).mpr ((incident_iff _ _ _).mp mem).symm
      have a := (pos (fun u => R u && decide (v ∈ incident u E)) xs).mpr
        ⟨u,full u,by simp [le,yes]⟩
      exact a
  have upper (u) (_ : u ∈ xs) : tally xs (fun x => f x u) ≤ D * bit (R u) := by
    cases e : R u with
    | true =>
      simp only [f,e,Bool.true_and,show bit true = 1 by rfl,Nat.mul_one]
      exact Nat.le_trans (boundedCount xs (incident u E) nd) (bound u)
    | false =>
      simp only [tally,f,e,Bool.false_and,show bit false = 0 by rfl,Nat.mul_zero]
      exact Nat.le_of_eq (zeros xs)
  have lo := sumMonotone xs _ _ lower
  rw [exchange xs xs f] at lo
  have hi := sumMonotone xs _ _ upper
  have total (l : List V) : tally l (fun u => D * bit (R u)) = D * count R l := by
    induction l with
    | nil => simp [tally,count]
    | cons a l ih =>
      change D * bit (R a) + tally l _ = D * (bit (R a) + count R l)
      rw [Nat.mul_add,ih]
  rw [total] at hi
  have b := Nat.le_trans lo hi
  change count (fun v => !R v) xs ≤ D * count R xs at b
  have := opposite R xs
  rw [Nat.add_mul,Nat.one_mul]
  omega
end SparseGraph
#print axioms SparseGraph.largePart

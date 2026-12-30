import Rectangle
namespace Line.Finite
variable {α β : Type}

noncomputable def keep (L : List α) (p : α → Prop) : List α := by
  classical
  exact L.filter (fun x => decide (p x))
noncomputable def cnt (L : List α) (p : α → Prop) := (keep L p).length
@[simp] theorem kept (L : List α) (p : α → Prop) (x : α) :
    x ∈ keep L p ↔ x ∈ L ∧ p x := by
  classical
  simp [keep]
theorem distinct {L : List α} (d : L.Nodup) (p : α → Prop) : (keep L p).Nodup := by
  classical
  exact d.filter _
@[simp] theorem none (p : α → Prop) : cnt [] p = 0 := rfl

theorem step (a : α) (L : List α) (p : α → Prop) [Decidable (p a)] :
    cnt (a::L) p = cnt L p + if p a then 1 else 0 := by
  by_cases e : p a <;> simp [cnt,keep,e]

theorem split (L : List α) (p : α → Prop) :
    cnt L p + cnt L (fun x => ¬p x) = L.length := by
  classical
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [step,step,List.length_cons]
    by_cases e : p x <;> simp [e] <;> omega

theorem mono {L : List α} {p q : α → Prop} (h : ∀ x ∈ L, p x → q x) :
    cnt L p ≤ cnt L q := by
  classical
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [step,step]
    have := ih (fun w hw => h w (.tail _ hw))
    have := h a (by simp)
    split <;> split <;> first | omega | grind

theorem reduce (L : List α) (p q : α → Prop) :
    cnt (keep L p) q = cnt L (fun x => p x ∧ q x) := by
  classical
  unfold cnt keep
  rw [List.filter_filter]
  simp [Bool.and_comm]

theorem union (L : List α) (p q r : α → Prop) (h : ∀ x ∈ L, r x → p x ∨ q x) :
    cnt L r ≤ cnt L p + cnt L q := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [step,step,step]
    have := ih (fun w hw => h w (.tail _ hw))
    have := h a (by simp)
    split <;> split <;> split <;> first | omega | grind

def total (L : List α) (f : α → Nat) := (L.map f).sum
@[simp] theorem tot0 (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem tot1 (x : α) (L : List α) (f : α → Nat) :
    total (x::L) f = f x + total L f := rfl

theorem interchange (A : List α) (D : List β) (p : α → β → Prop) :
    total A (fun x => cnt D (p x)) = total D (fun y => cnt A (fun x => p x y)) := by
  classical
  induction A with
  | nil => simp;induction D with
    | nil => rfl
    | cons x D ih => rw [tot1,Nat.zero_add,←ih]
  | cons a A ih =>
    rw [tot1,ih]
    clear ih
    induction D with
    | nil => simp
    | cons b D ih =>
      rw [tot1,tot1,step,step]
      omega

theorem sum_le {L : List α} {f : α → Nat} (a : Nat) (h : ∀ x ∈ L, f x ≤ a) :
    total L f ≤ L.length*a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have := ih (fun w hw => h w (.tail _ hw))
    have := h b (by simp)
    rw [tot1,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem sum_eq {L : List α} {f : α → Nat} (a : Nat) (h : ∀ x ∈ L, f x = a) :
    total L f = L.length*a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [tot1,List.length_cons,Nat.add_mul,Nat.one_mul,h b (by simp),
      ih (fun w hw => h w (.tail _ hw)),Nat.add_comm]

theorem ratio {L : List α} {f g : α → Nat} {n m : Nat}
    (h : n*total L f ≤ m*total L g) (pos : 0 < total L g) :
    ∃ x ∈ L, 0 < g x ∧ n*f x ≤ m*g x := by
  suffices aux : ∀ A : List α, (∀ x ∈ A, 0 < g x → m*g x < n*f x) →
      (m*total A g ≤ n*total A f ∧ (0 < total A g → m*total A g < n*total A f)) by
    apply Classical.byContradiction
    intro e
    exact Nat.not_lt_of_le h ((aux L (fun x hx u => Nat.lt_of_not_ge
      (fun b => e ⟨x,hx,u,b⟩))).2 pos)
  intro A
  induction A with
  | nil => simp
  | cons a A ih =>
    intro e
    have := ih (fun x hx => e x (.tail _ hx))
    have := e a (by simp)
    rw [tot1,tot1,Nat.mul_add,Nat.mul_add]
    by_cases z : g a=0
    · simp [z] at *;omega
    · omega

theorem image_nd {L : List α} (nd : L.Nodup) {f : α → β}
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x=f y → x=y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih v (fun x hx y hy => inj x (.tail _ hx) y (.tail _ hy))⟩
    intro e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    exact u ((inj x (.tail _ hx) a (by simp) eq) ▸ hx)

theorem sum_union (A : List α) (L : List β) (p : α → β → Prop) (q : β → Prop)
    (h : ∀ y ∈ L, q y → ∃ x ∈ A, p x y) :
    cnt L q ≤ total A (fun x => cnt L (p x)) := by
  classical
  induction A generalizing q with
  | nil =>
    have e : keep L q = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [kept]
      simpa using h
    simp [cnt,e]
  | cons a A ih =>
    have u := union L (p a) (fun y => ∃ x ∈ A, p x y) q (by simpa using h)
    have v := ih _ (fun _ _ t => t)
    rw [tot1]
    omega
end Line.Finite

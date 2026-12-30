import Section
namespace Fold
variable {A B : Type} {p : A → B} {R : A → A → Prop}

/-- Modify the suffix after a seam in a lifted quotient walk.
The representative at the seam is fixed, so no step grows. -/
theorem modify (f : A → A) (same : ∀ x, p (f x) = p x)
    (iso : ∀ x y, R x y → R (f x) (f y))
    {x y : A} {l : List A} (w : Walk (Sq R) x l y) :
    Walk (Sq R) (f x) (l.map f) (f y) ∧ (l.map f).map p = l.map p := by
  refine ⟨?_,by simp [List.map_map,Function.comp_def,same]⟩
  induction w with
  | nil => exact .nil _
  | cons e _ ih =>
    apply Walk.cons _ ih
    rcases e with e|⟨z,a,b⟩
    · exact .inl (iso _ _ e)
    · exact .inr ⟨f z,iso _ _ a,iso _ _ b⟩

theorem repairAt {x y a : A} {l : List A} (w : Walk (Sq R) x l y)
    (seam : B) (hit : seam ∈ l.map p)
    (repair : ∀ v, p v = seam → ∃ f : A → A, f v = v ∧ f y = a ∧
      (∀ u, p (f u) = p u) ∧ ∀ u b, R u b → R (f u) (f b)) :
    ∃ t, Walk (Sq R) x t a ∧ t.map p = l.map p := by
  induction w with
  | nil => simp at hit
  | @cons u b z l e w ih =>
    rcases List.mem_cons.mp hit with q|q
    · obtain ⟨f,fix,finish,same,iso⟩ := repair u q.symm
      obtain ⟨walk,m⟩ := modify f same iso (Walk.cons e w)
      rw [fix,finish] at walk
      exact ⟨_,walk,m⟩
    · obtain ⟨t,walk,m⟩ := ih q repair
      exact ⟨u::t,.cons e walk,by simp [m]⟩

/-- The seam can be supplied at just one representative if transport
is reversible and preserves the unordered constant pair. -/
theorem seamCycle (mobile : Mobile p R) (a b : A)
    (fibre : ∀ y, p y = p a → y = a ∨ y = b)
    (seam : B)
    (repair : ∀ v, p v = seam → ∃ f : A → A, f v = v ∧ f b = a ∧
      (∀ u, p (f u) = p u) ∧ ∀ u z, R u z → R (f u) (f z))
    {l : List B} (w : Walk (Sq (Edge p R)) (p a) l (p a)) (nd : l.Nodup)
    (full : ∀ z, z ∈ l) :
    ∃ t, Walk (Sq R) a t a ∧ t.map p = l ∧ (t.map p).Nodup ∧ ∀ z, z ∈ t.map p := by
  obtain ⟨y,u,ey,eu,walk⟩ := lift mobile w (a:=a) rfl
  suffices ∃ t, Walk (Sq R) a t a ∧ t.map p = l by
    obtain ⟨t,m,h⟩ := this
    exact ⟨t,m,h,h.symm ▸ nd, by rw [h];exact full⟩
  rcases fibre y ey with h|h
  · subst y;exact ⟨u,walk,eu⟩
  · subst y
    obtain ⟨t,m,e⟩ := repairAt walk seam (by rw [eu];exact full seam) repair
    exact ⟨t,m,e.trans eu⟩
end Fold
#print axioms Fold.seamCycle

namespace Fold
abbrev W (n : Nat) := Fin n → Bool
def One {n} (x y : W n) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def action {n} (s : Fin n → Fin n) (c : Bool) (x : W n) : W n :=
  fun i => x (s i) ^^ c

theorem oneIso {n} {s r : Fin n → Fin n} (sr : ∀ i, s (r i) = i)
    (rs : ∀ i, r (s i) = i) (c : Bool) (x y : W n) (e : One x y) :
    One (action s c x) (action s c y) := by
  obtain ⟨i,ne,all⟩ := e
  refine ⟨r i,?_,?_⟩
  · simp [action,sr,ne]
  · intro j h
    have : s j ≠ i := fun he => h ((rs j).symm.trans (congrArg r he))
    simp [action,all _ this]

/-- Choose one point of every two-cycle of a fixed-point-free involution. -/
def transv {n} (s : Fin n → Fin n) : W n := fun i => decide (i.val < (s i).val)

theorem evenClosure {n} {B : Type} (p : W n → B) (mobile : Mobile p One)
    (fibre : ∀ y, p y = p (fun _ => false) → y = (fun _ => false) ∨ y = (fun _ => true))
    (s : Fin n → Fin n) (invol : ∀ i, s (s i) = i) (free : ∀ i, s i ≠ i)
    (symm : ∀ x, p (action s true x) = p x)
    (transport : ∀ x y, p x = p y → ∃ (u v : Fin n → Fin n) (c : Bool),
      (∀ i, u (v i) = i) ∧ (∀ i, v (u i) = i) ∧ action u c x = y ∧
      (∀ z, p (action u c z) = p z) ∧ (∀ z, p (action v c z) = p z))
    {l : List B} (w : Walk (Sq (Edge p One)) (p (fun _ => false)) l (p (fun _ => false)))
    (nd : l.Nodup) (full : ∀ z, z ∈ l) :
    ∃ t, Walk (Sq One) (fun _ : Fin n => false) t (fun _ => false) ∧
      t.map p = l ∧ (t.map p).Nodup ∧ ∀ z, z ∈ t.map p := by
  apply seamCycle mobile _ _ fibre (p (transv s)) _ w nd full
  intro x hx
  obtain ⟨u,v,c,uv,vu,toX,U,V⟩ := transport (transv s) x hx.symm
  refine ⟨fun y => action u c (action s true (action v c y)),?_,?_,?_,?_⟩
  · have inv : action v c x = transv s := by
      rw [← toX]
      funext i
      simp [action,uv]
    have fixed : action s true (transv s) = transv s := by
      funext i
      have ne : (s i).val ≠ i.val := fun eq => free i (Fin.ext eq)
      by_cases lt : i.val < (s i).val
      · have no : ¬ (s i).val < i.val := by omega
        simp [action,transv,invol,lt,no]
      · have rev : (s i).val < i.val := by omega
        simp [action,transv,invol,lt,rev]
    dsimp only
    rw [inv,fixed,toX]
  · funext i
    cases c <;> rfl
  · intro y
    dsimp only;rw [U,symm,V]
  · intro y z e
    exact oneIso uv vu c _ _ (oneIso invol invol true _ _ (oneIso vu uv c _ _ e))
end Fold
#print axioms Fold.evenClosure

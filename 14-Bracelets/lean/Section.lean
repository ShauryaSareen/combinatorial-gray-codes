import Std
namespace Fold
variable {A B : Type} {p : A → B} {R : A → A → Prop}
def Edge (p : A → B) (R : A → A → Prop) (b c : B) :=
  ∃ x y, p x = b ∧ p y = c ∧ R x y
def Sq (E : A → A → Prop) (x y : A) := E x y ∨ ∃ z, E x z ∧ E z y
def Mobile (p : A → B) (R : A → A → Prop) :=
  ∀ a b, p a = p b → ∃ f : A → A, f b = a ∧ (∀ x, p (f x) = p x) ∧
    ∀ x y, R x y → R (f x) (f y)
theorem step (h : Mobile p R) {a : A} {c : B} (e : Edge p R (p a) c) :
    ∃ d, p d = c ∧ R a d := by
  obtain ⟨b,x,eq,rfl,be⟩ := e
  obtain ⟨f,fa,inv,iso⟩ := h a b eq.symm
  exact ⟨f x, inv x, fa ▸ iso b x be⟩
theorem jump (h : Mobile p R) {a : A} {c : B} (e : Sq (Edge p R) (p a) c) :
    ∃ d, p d = c ∧ Sq R a d := by
  rcases e with e|⟨z,e,t⟩
  · obtain ⟨d,s,u⟩ := step h e
    exact ⟨d,s,.inl u⟩
  obtain ⟨w,rfl,u⟩ := step h e
  obtain ⟨d,s,v⟩ := step h t
  exact ⟨d,s,.inr ⟨w,u,v⟩⟩
inductive Walk (E : A → A → Prop) : A → List A → A → Prop
| nil (x) : Walk E x [] x
| cons {x y z l} : E x y → Walk E y l z → Walk E x (x::l) z
theorem lift (h : Mobile p R) {a : A} {b c : B} {l : List B}
    (w : Walk (Sq (Edge p R)) b l c) (start : p a = b) :
    ∃ d t, p d = c ∧ t.map p = l ∧ Walk (Sq R) a t d := by
  induction w generalizing a with
  | nil => exact ⟨a,[],start,rfl,.nil _⟩
  | cons e _ ih =>
    obtain ⟨u,eq,st⟩ := jump h (start.symm ▸ e : Sq (Edge p R) (p a) _)
    obtain ⟨d,t,ed,et,wt⟩ := ih eq
    exact ⟨d,a::t,ed,by simp [start,et],.cons st wt⟩
theorem cycle (h : Mobile p R) (a : A) (fixed : ∀ x, p x = p a → x = a)
    (l : List B) (w : Walk (Sq (Edge p R)) (p a) l (p a)) (nd : l.Nodup)
    (full : ∀ b, b ∈ l) :
    ∃ t, Walk (Sq R) a t a ∧ (t.map p).Nodup ∧ ∀ b, b ∈ t.map p := by
  obtain ⟨d,t,ed,et,wt⟩ := lift h w (a:=a) rfl
  rw [fixed d ed] at wt
  exact ⟨t,wt,et.symm ▸ nd, by rw [et]; exact full⟩
-- Every retained profile has an increasing prefix and a horizontal exit.
def Keep (s b i j : Nat) := 2*i < s ∨ (2*i = s ∧ 2*j ≤ b)
theorem interior (s b i j u v : Nat) (k : Keep s b i j)
    (hu : u ≤ i) (_hv : v ≤ j) (lt : u < i ∨ v < j) :
    2*u < s ∨ (2*u = s ∧ 2*v < b) := by unfold Keep at k; omega
theorem exit_one (s b i : Nat) (k : Keep s b i 0) (hb : 3 ≤ b) :
    2*i < s ∨ (2*i = s ∧ 2 < b) := by unfold Keep at k; omega
end Fold
#print axioms Fold.cycle

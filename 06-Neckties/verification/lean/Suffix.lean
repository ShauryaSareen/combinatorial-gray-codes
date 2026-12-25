import Pairs
namespace Eight.Lift
open DD
variable {A X : Type} {E : X → X → Prop} {P : A → X → Prop}
 {B : A → A → Prop} {a b : A} {l : List A} {u v : X} {s : List X}
/-- A word walk aligned with a list of orbit labels, including its endpoints. -/
inductive Trace (E : X → X → Prop) (P : A → X → Prop) :
    X → List X → X → List A → Prop where
| one {a x} : P a x → Trace E P x [x] x [a]
| join {x y z t i j r w} : Trace E P x i y r → E y z → Trace E P z j t w →
    Trace E P x (i++j) t (r++w)

theorem Trace.route (h : Trace E P u s v l) : Route E u s v := by
  induction h with
  | one => exact .one _
  | join _ e _ f g => exact f.join e g

theorem Trace.visit (h : Trace E P u s v l) (ha : a∈l) : ∃ x∈s, P a x := by
  induction h with
  | one f => rcases List.mem_singleton.mp ha with rfl;exact ⟨_,by simp,f⟩
  | join _ _ _ f g =>
    rcases List.mem_append.mp ha with i|j
    · obtain ⟨x,k,b⟩ := f i;exact ⟨x,List.mem_append_left _ k,b⟩
    obtain ⟨x,k,b⟩ := g j;exact ⟨x,List.mem_append_right _ k,b⟩

theorem Trace.label (h : Trace E P u s v l) {x : X} (hx : x∈s) : ∃ i∈l, P i x := by
  induction h with
  | one f => rcases List.mem_singleton.mp hx with rfl;exact ⟨_,by simp,f⟩
  | join _ _ _ f g =>
    rcases List.mem_append.mp hx with i|j
    · obtain ⟨d,k,b⟩ := f i;exact ⟨d,List.mem_append_left _ k,b⟩
    obtain ⟨d,k,b⟩ := g j;exact ⟨d,List.mem_append_right _ k,b⟩

def Separate (P : A → X → Prop) (l : List A) (R : X → X → Prop) :=
  ∀ i∈l, ∀ j∈l, ∀ x y, P i x → P j y → R x y → i=j

theorem Trace.unique {R : X → X → Prop} (h : Trace E P u s v l)
    (ref : ∀ x, R x x) (nd : l.Nodup) (sep : Separate P l R) :
    s.Nodup ∧ ∀ x∈s, ∀ y∈s, R x y → x=y := by
  induction h with
  | one => simp
  | @join x y z t i j p q r _ w f g =>
    obtain ⟨m,n,d⟩ := List.nodup_append.mp nd
    obtain ⟨a,b⟩ := f m (fun _ u _ v => sep _ (List.mem_append_left _ u) _ (List.mem_append_left _ v))
    obtain ⟨c,e⟩ := g n (fun _ u _ v => sep _ (List.mem_append_right _ u) _ (List.mem_append_right _ v))
    have ban : ∀ o∈i, ∀ k∈j, R o k ∨ R k o → False := by
      intro o ho k hk h
      obtain ⟨u,hu,pu⟩ := r.label ho
      obtain ⟨v,hv,pv⟩ := w.label hk
      have ml := List.mem_append_left q hu
      have mr := List.mem_append_right p hv
      rcases h with h|h
      · exact d u hu v hv (sep u ml v mr o k pu pv h)
      exact d u hu v hv (sep v mr u ml k o pv pu h).symm
    refine ⟨List.nodup_append.mpr ⟨a,c,?_⟩,?_⟩
    · rintro o ho k hk rfl;exact ban o ho o hk (.inl (ref o))
    intro o ho k hk h
    rcases List.mem_append.mp ho with ho|ho <;> rcases List.mem_append.mp hk with hk|hk
    · exact b _ ho _ hk h
    · exact (ban o ho k hk (.inl h)).elim
    · exact (ban k hk o ho (.inr h)).elim
    exact e _ ho _ hk h

def Carries (E : X → X → Prop) (P : A → X → Prop) (g : X → X) :=
  (∀ i x, P i x → P i (g x)) ∧ (∀ x y, E x y → E (g x) (g y))

theorem Trace.all {g : X → X} (c : Carries E P g) (h : Trace E P u s v l) :
    Trace E P (g u) (s.map g) (g v) l := by
  induction h with
  | one f => exact .one (c.1 _ _ f)
  | join _ e _ f j => rw [List.map_append];exact f.join (c.2 _ _ e) j

theorem Trace.suffix {g : X → X} (c : Carries E P g) (h : Trace E P u s v l)
    (hit : a∈l) (fix : ∀ x, P a x → g x=x) : ∃ w, Trace E P u w (g v) l := by
  induction h with
  | one f =>
    rcases List.mem_singleton.mp hit with rfl
    rw [fix _ f];exact ⟨_,.one f⟩
  | join h e k f j =>
    rcases List.mem_append.mp hit with hit|hit
    · obtain ⟨_,w⟩ := f hit
      exact ⟨_,w.join (c.2 _ _ e) (k.all c)⟩
    obtain ⟨_,w⟩ := j hit;exact ⟨_,h.join e w⟩

def Step (B : A → A → Prop) (E : X → X → Prop) (P : A → X → Prop) :=
  ∀ i j, B i j → ∀ x, P i x → ∃ y, E x y ∧ P j y

theorem walkUp (step : Step B E P) (r : Route B a l b) (h : P a u) :
    ∃ s v, Trace E P u s v l ∧ P b v := by
  induction r generalizing u with
  | one => exact ⟨_,_,.one h,h⟩
  | join _ e _ f g =>
    obtain ⟨_,v,r,k⟩ := f h
    obtain ⟨_,i,j⟩ := step _ _ e v k
    obtain ⟨_,_,w,z⟩ := g j
    exact ⟨_,_,r.join i w,z⟩

theorem closed (step : Step B E P) (r : Route B a l b) (seam : B b a) (h : P a u)
    (fix : ∀ x, P a x → x=u ∨ ∃ g i, Carries E P g ∧ i∈l ∧
        (∀ y, P i y → g y=y) ∧ g x=u) :
    ∃ s v, Trace E P u s v l ∧ E v u := by
  obtain ⟨s,v,t,j⟩ := walkUp step r h
  obtain ⟨x,e,f⟩ := step _ _ seam v j
  rcases fix x f with rfl|⟨g,i,c,k,d,p⟩
  · exact ⟨_,_,t,e⟩
  obtain ⟨_,w⟩ := t.suffix c k d
  exact ⟨_,_,w,p ▸ c.2 _ _ e⟩
end Eight.Lift

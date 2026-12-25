import Std

/-! A list with prescribed endpoints. Tour.expand concatenates entire fibre paths.
The alignment premise transfers coverage from coarse orbits to exact fibres. -/
namespace W1
variable {I J : Type} {R E : I → I → Prop} {V : I → Prop} {s t : I} {l : List I}

inductive Road (E : I → I → Prop) : I → I → List I → Prop
| one (x) : Road E x x [x]
| cons {x y z m} : E x y → Road E y z m → Road E x z (x::m)

theorem Road.starts (h : Road E s t l) : s ∈ l := by cases h <;> simp

theorem Road.join {u v m} (h : Road E s t l) (k : Road E u v m) (e : E t u) :
    Road E s v (l++m) := by
  induction h with
  | one => exact .cons e k
  | cons f _ ih => exact .cons f (ih e)

def Tour (V : I → Prop) (R E : I → I → Prop) (s t : I) : Prop :=
  ∃ l, Road E s t l ∧ (∀ x ∈ l, V x) ∧ l.Pairwise (fun x y => ¬R x y) ∧
    (∀ w, V w → ∃ y ∈ l, R w y)

theorem Tour.map {A : J → Prop} {B D : J → J → Prop}
    (h : Tour V R E s t) (f : I → J)
    (val : ∀ x, V x → A (f x))
    (sep : ∀ x y, V x → V y → B (f x) (f y) → R x y)
    (edge : ∀ x y, V x → V y → E x y → D (f x) (f y))
    (cov : ∀ w, A w → ∃ z, V z ∧ ∀ y, V y → R z y → B w (f y)) :
    Tour A B D (f s) (f t) := by
  obtain ⟨l,r,v,p,c⟩ := h
  refine ⟨l.map f,?_,?_,List.pairwise_map.mpr (p.imp_of_mem (fun a b n g => n (sep _ _ (v _ a) (v _ b) g))),?_⟩
  · clear p c
    induction r with
    | one => exact .one _
    | cons g q ih =>
      have u := fun x m => v x (List.mem_cons_of_mem _ m)
      exact .cons (edge _ _ (v _ (by simp)) (u _ q.starts) g) (ih u)
  · intro x m
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    exact val _ (v y a)
  intro w hw
  obtain ⟨z,hz,g⟩ := cov w hw
  obtain ⟨y,m,e⟩ := c z hz
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,g y (v y m) e⟩

theorem Tour.rev (h : Tour V R E s t) (rs : ∀ x y, R x y → R y x)
    (es : ∀ x y, E x y → E y x) : Tour V R E t s := by
  obtain ⟨l,r,v,p,c⟩ := h
  refine ⟨l.reverse,?_,by simpa,List.pairwise_reverse.mpr (p.imp (fun n e => n (rs _ _ e))),by simpa⟩
  clear v p c
  induction r with
  | one => exact .one _
  | cons e _ ih => rw [List.reverse_cons]; exact ih.join (.one _) (es _ _ e)

theorem Tour.expand {A : J → Prop} {B D : J → J → Prop} {a b : J}
    (h : Tour V R E s t) (f : J → I) (In Out : I → J → Prop)
    (val : ∀ x, A x → V (f x))
    (pr : ∀ x y, A x → A y → B x y → R (f x) (f y))
    (align : ∀ x i, A x → V i → R (f x) i →
      ∃ z, A z ∧ f z=i ∧ ∀ y, B z y → B x y)
    (first : In s a) (last : Out t b)
    (mid : ∀ x y, V x → V y → E x y → ∃ u v, Out x u ∧ In y v ∧ D u v)
    (fib : ∀ x u v, V x → In x u → Out x v → Tour (fun w => A w ∧ f w=x) B D u v) :
    Tour A B D a b := by
  obtain ⟨l,r,g,p,c⟩ := h
  suffices aux : ∃ m, Road D a b m ∧ (∀ x ∈ m, A x ∧ f x ∈ l) ∧ m.Pairwise (fun x y => ¬B x y) ∧
      ∀ w, A w → f w ∈ l → ∃ y ∈ m, B w y by
    obtain ⟨m,d,v,q,k⟩ := aux
    refine ⟨m,d,fun x j => (v x j).1,q,?_⟩
    intro w hw
    obtain ⟨i,t',u⟩ := c _ (val _ hw)
    obtain ⟨z,zv,ze,zz⟩ := align _ _ hw (g i t') u
    obtain ⟨y,j,e⟩ := k z zv (by rwa [ze])
    exact ⟨_,j,zz _ e⟩
  clear c
  induction r generalizing a with
  | one x =>
    obtain ⟨m,d,v,q,k⟩ := fib x a b (g _ (by simp)) first last
    exact ⟨m,d,by simpa,q,fun w hw he => k _ ⟨hw,by simpa using he⟩⟩
  | @cons x y z l e r ih =>
    have gx := g x (by simp)
    have gl := fun i mi => g i (List.mem_cons_of_mem x mi)
    obtain ⟨u,v,o,i,j⟩ := mid _ _ gx (gl _ r.starts) e
    obtain ⟨nn,pp⟩ := List.pairwise_cons.mp p
    obtain ⟨m,d,mv,mq,mk⟩ := fib _ _ _ gx first o
    obtain ⟨n,d',nv,nq,nk⟩ := ih i last gl pp
    refine ⟨m++n,d.join d' j,?_,List.pairwise_append.mpr ⟨mq,nq,?_⟩,?_⟩
    · intro w mw
      rcases List.mem_append.mp mw with h|h
      · exact ⟨(mv _ h).1,List.mem_cons.mpr (.inl (mv _ h).2)⟩
      exact ⟨(nv _ h).1,List.mem_cons.mpr (.inr (nv _ h).2)⟩
    · intro w mw r' mr he
      have := pr _ _ (mv _ mw).1 (nv _ mr).1 he
      rw [(mv _ mw).2] at this
      exact nn _ (nv _ mr).2 this
    intro w hw he
    rcases List.mem_cons.mp he with g|g
    · obtain ⟨w',f',q⟩ := mk _ ⟨hw,g⟩
      exact ⟨_,List.mem_append.mpr (.inl f'),q⟩
    obtain ⟨w',f',q⟩ := nk _ hw g
    exact ⟨_,List.mem_append.mpr (.inr f'),q⟩
end W1

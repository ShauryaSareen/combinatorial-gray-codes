import CellGeometry
/-! F1-08. Growing a closed walk by whole blocks. The state keeps, for every block already
    present, one reserved edge for each contact whose target block is still missing.
    A state of maximal length has no missing targets. No order of detours is prescribed. -/
namespace Growth
open DD RowPair LocalCube
open scoped Classical
variable {n d i j : Nat} {x y z u v w a b u' v' x' y' : W} {A B L Q : List W}

def Rot (u v : W) : Prop := ∃ i, R u i=v
def In (L : List W) (w : W) : Prop := ∃ z∈L, Rot z w
/-- the same unordered edge up to a common rotation -/
def Same (a b u v : W) : Prop :=
  ∃ i j, (R a i=R u j ∧ R b i=R v j) ∨ (R a i=R v j ∧ R b i=R u j)

theorem edge_rot (n0 : 0<n) (px : Per x n) (py : Per y n) (e : Edge x y n) (i) :
    Edge (R x i) (R y i) n := by
  obtain ⟨k,kl,ne,eq⟩ := e
  have key (j) : (i+(n-i%n+j))%n=j%n := by
    have := Nat.mod_lt i n0
    have h := Nat.mod_add_div i n
    rw [show i+(n-i%n+j)=j+n*(i/n+1) by rw [Nat.mul_add,Nat.mul_one]; omega,Nat.add_mul_mod_self_left]
  refine ⟨(n-i%n+k)%n,Nat.mod_lt _ n0,?_,?_⟩
  · rw [(px.rot i).bit,(py.rot i).bit]
    change x _≠y _
    rw [←px.bit,←py.bit,key,Nat.mod_eq_of_lt kl]
    exact ne
  intro j jl jn
  change x _=y _
  rw [←px.bit,←py.bit]
  apply eq _ (Nat.mod_lt _ n0)
  intro h
  apply jn
  have := Nat.mod_lt i n0
  have h2 := Nat.mod_add_div i n
  rw [←h,Nat.add_mod_mod,show n-i%n+(i+j)=j+n*(i/n+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt jl]

theorem trail_per_rot (n0 : 0<n) (t : Trail n x L y) (p : ∀ w∈L, Per w n) (i) :
    Trail n (R x i) (L.map (R · i)) (R y i) := by
  induction t with
  | single => exact .single _
  | step e t ih =>
    have q := fun w hw => p w (List.mem_cons_of_mem _ hw)
    exact .step (edge_rot n0 (p _ (by simp)) (q _ (head t)) e i) (ih q)

theorem last_mem (t : Trail n x L y) : y∈L := by
  induction t with
  | single => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem trail_reverse (t : Trail n x L y) : Trail n y L.reverse x := by
  induction t with
  | single => exact .single _
  | step e t ih =>
    rw [List.reverse_cons]
    exact link ih (back e) (.single _)

theorem trail_form (t : Trail n x L y) : ∃ T, L=x::T := by cases t <;> exact ⟨_,rfl⟩
theorem trail_last (t : Trail n x L y) : ∃ T, L=T++[y] := by
  obtain ⟨T,e⟩ := trail_form (trail_reverse t)
  exact ⟨T.reverse,by rw [←List.reverse_reverse L,e]; simp⟩

theorem trail_split (t : Trail n x (A++u::v::B) y) :
    Trail n x (A++[u]) u ∧ Edge u v n ∧ Trail n v (v::B) y := by
  induction A generalizing x with
  | nil =>
    cases t with
    | step e s =>
      obtain ⟨_,h⟩ := trail_form s
      injection h with h _
      subst h
      exact ⟨.single _,e,s⟩
  | cons c A ih =>
    cases hh : A++u::v::B with
    | nil => simp at hh
    | cons r M =>
      rw [List.cons_append,hh] at t
      cases t with
      | step e s =>
        rw [←hh] at s
        obtain ⟨p,q,r⟩ := ih s
        exact ⟨.step e p,q,r⟩

theorem occurs_left (h : Occurs a b A) (B) : Occurs a b (A++B) := by
  obtain ⟨L,Q,rfl⟩ := h; exact ⟨L,Q++B,by simp⟩
theorem occurs_right (h : Occurs a b B) (A) : Occurs a b (A++B) := by
  obtain ⟨L,Q,rfl⟩ := h; exact ⟨A++L,Q,by simp⟩
theorem occurs_joint (s : Trail n x A u) (t : Trail n v B y) : Occurs u v (A++B) := by
  obtain ⟨T,rfl⟩ := trail_last s
  obtain ⟨S,rfl⟩ := trail_form t
  exact ⟨T,S,by simp⟩
theorem occurs_append (s : Trail n x A u) (t : Trail n v B y) (h : Occurs a b (A++B)) :
    Occurs a b A ∨ (a=u ∧ b=v) ∨ Occurs a b B := by
  induction s with
  | single z =>
    obtain ⟨L,Q,e⟩ := h
    cases L with
    | nil =>
      obtain ⟨S,rfl⟩ := trail_form t
      simp at e
      exact .inr (.inl ⟨e.1.symm,e.2.1.symm⟩)
    | cons c L =>
      simp at e
      exact .inr (.inr ⟨L,Q,e.2⟩)
  | @step p q r T e s ih =>
    obtain ⟨L,Q,g⟩ := h
    cases L with
    | nil =>
      obtain ⟨S,rfl⟩ := trail_form s
      simp at g
      exact .inl ⟨[],S,by simp [g.1,g.2.1]⟩
    | cons c L =>
      simp at g
      rcases ih ⟨L,Q,g.2⟩ with ⟨M,N,h⟩|h|h
      · exact .inl ⟨p::M,N,by simp [h]⟩
      · exact .inr (.inl h)
      exact .inr (.inr h)
theorem occurs_map (f : W → W) (h : Occurs a b A) : Occurs (f a) (f b) (A.map f) := by
  obtain ⟨L,Q,rfl⟩ := h; exact ⟨L.map f,Q.map f,by simp⟩
theorem occurs_reverse (h : Occurs a b A) : Occurs b a A.reverse := by
  obtain ⟨L,Q,rfl⟩ := h; exact ⟨Q.reverse,L.reverse,by simp⟩
theorem occurs_mem (h : Occurs a b A) : a∈A ∧ b∈A := by
  obtain ⟨L,Q,rfl⟩ := h; simp

structure Loop (n d : Nat) (x : W) (L : List W) (y : W) : Prop where
  trail : Trail n x L y
  close : Edge y (R x d) n
  per : ∀ w∈L, Per w n
  sep : L.Pairwise (fun v w => ¬Rot v w)

/-- u directly precedes v on the lifted closed walk, up to a common rotation -/
def Live (d : Nat) (x : W) (L : List W) (y u v : W) : Prop :=
  ∃ i, Occurs (R u i) (R v i) L ∨ (y=R u i ∧ R x d=R v i)
def LiveS (d : Nat) (x : W) (L : List W) (y u v : W) : Prop :=
  Live d x L y u v ∨ Live d x L y v u

theorem rot_symm (n0 : 0<n) (px : Per x n) (h : Rot x y) : Rot y x := by
  obtain ⟨i,rfl⟩ := h; exact RowCell.undo_rot n0 px i
theorem rot_trans (h : Rot x y) (g : Rot y z) : Rot x z := by
  obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := g; exact ⟨i+j,(rr _ _ _).symm⟩
theorem rot_per (px : Per x n) (h : Rot x y) : Per y n := by
  obtain ⟨i,rfl⟩ := h; exact px.rot i

theorem not_rot_symm (n0 : 0<n) (py : Per y n) (h : ¬Rot x y) : ¬Rot y x :=
  fun g => h (rot_symm n0 py g)
theorem not_rot_shift (n0 : 0<n) (_ : Per x n) (py : Per y n) (i j) (h : ¬Rot x y) :
    ¬Rot (R x i) (R y j) := fun g => h (rot_trans (rot_trans ⟨i,rfl⟩ g)
      (rot_symm n0 py ⟨j,rfl⟩))
theorem in_map (n0 : 0<n) (p : ∀ w∈A, Per w n) (i) : In (A.map (R · i)) w ↔ In A w := by
  constructor
  · rintro ⟨z,hz,g⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact ⟨t,ht,rot_trans ⟨i,rfl⟩ g⟩
  rintro ⟨z,hz,g⟩
  exact ⟨_,List.mem_map_of_mem hz,rot_trans (rot_symm n0 (p z hz) ⟨i,rfl⟩) g⟩
theorem in_append : In (A++B) w ↔ In A w ∨ In B w := by
  simp only [In,List.mem_append]
  constructor
  · rintro ⟨z,h|h,g⟩
    · exact .inl ⟨z,h,g⟩
    exact .inr ⟨z,h,g⟩
  rintro (⟨z,h,g⟩|⟨z,h,g⟩)
  · exact ⟨z,.inl h,g⟩
  exact ⟨z,.inr h,g⟩

/-- Start the loop just after a chosen live edge. -/
theorem cut (n0 : 0<n) (l : Loop n d x L y) (h : Live d x L y u v) :
    ∃ x' L' y' i, Loop n d x' L' y' ∧ y'=R u i ∧ R x' d=R v i ∧ (∀ w, In L' w ↔ In L w) ∧
      L'.length=L.length ∧ ∀ a b, Live d x L y a b → Live d x' L' y' a b := by
  obtain ⟨i,h|⟨h,g⟩⟩ := h
  · obtain ⟨A,B,rfl⟩ := h
    obtain ⟨s,e,t⟩ := trail_split l.trail
    have pA : ∀ w∈A++[R u i], Per w n := fun w hw => l.per w (by simp at hw ⊢; grind)
    have pB : ∀ w∈R v i::B, Per w n := fun w hw => l.per w (by simp at hw ⊢; grind)
    have sA := trail_per_rot n0 s pA d
    have eq : A++R u i::R v i::B=(A++[R u i])++(R v i::B) := by simp
    refine ⟨R v i,(R v i::B)++(A++[R u i]).map (R · d),R (R u i) d,i+d,
      ⟨link t l.close sA,?_,?_,?_⟩,rr _ _ _,rr _ _ _,?_,?_,?_⟩
    · exact edge_rot n0 (pA _ (by simp)) (pB _ (by simp)) e d
    · intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact pB w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact (pA z hz).rot d
    · have q := l.sep
      rw [eq,List.pairwise_append] at q
      refine List.pairwise_append.mpr ⟨q.2.1,?_,?_⟩
      · apply List.pairwise_map.mpr
        exact q.1.imp_of_mem fun ha hb h => not_rot_shift n0 (pA _ ha) (pA _ hb) d d h
      intro a ha b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      have h := not_rot_shift n0 (pB _ ha) (pA _ hz) 0 d
        (not_rot_symm n0 (pB _ ha) (q.2.2 z hz a ha))
      rwa [r0] at h
    · intro w
      rw [eq,in_append,in_append,in_map n0 pA]
      exact Or.comm
    · simp; omega
    rintro a b ⟨j,h|⟨h,g⟩⟩
    · rw [eq] at h
      rcases occurs_append s t h with h|⟨h,g⟩|h
      · exact ⟨j+d,.inl (by rw [←rr,←rr]; exact occurs_right (occurs_map _ h) _)⟩
      · exact ⟨j+d,.inr ⟨by rw [←rr,h],by rw [←rr,g]⟩⟩
      exact ⟨j,.inl (occurs_left h _)⟩
    refine ⟨j,.inl ?_⟩
    rw [←h,←g]
    exact occurs_joint t sA
  exact ⟨x,L,y,i,l,h,g,fun _ => Iff.rfl,rfl,fun _ _ h => h⟩

theorem insert_forward (n0 : 0<n) (l : Loop n d x L y) (h : Live d x L y u v)
    (t : Trail n u' Q v') (pu : Per u n) (pv : Per v n) (e : Edge u u' n) (f : Edge v' v n)
    (pQ : ∀ w∈Q, Per w n)
    (sQ : Q.Pairwise (fun v w => ¬Rot v w)) (new : ∀ w∈Q, ¬In L w) :
    ∃ x' L' y', Loop n d x' L' y' ∧ (∀ w, In L' w ↔ In L w ∨ In Q w) ∧
      L.length<L'.length ∧
      (∀ a b, Live d x L y a b → Same a b u v ∨ Live d x' L' y' a b) ∧
      (∀ a b, Occurs a b Q → Live d x' L' y' a b) := by
  obtain ⟨x1,L1,y1,i,l1,yu,xv,mem,len,live⟩ := cut n0 l h
  have tQ := trail_per_rot n0 t pQ i
  refine ⟨x1,L1++Q.map (R · i),R v' i,⟨link l1.trail ?_ tQ,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [yu]; exact edge_rot n0 pu (pQ _ (head t)) e i
  · rw [xv]; exact edge_rot n0 (pQ _ (last_mem t)) pv f i
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact l1.per w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact (pQ z hz).rot i
  · refine List.pairwise_append.mpr ⟨l1.sep,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact sQ.imp_of_mem fun ha hb h => not_rot_shift n0 (pQ _ ha) (pQ _ hb) i i h
    intro a ha b hb g
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact new z hz ((mem z).mp ⟨a,ha,rot_trans g (rot_symm n0 (pQ z hz) ⟨i,rfl⟩)⟩)
  · intro w; rw [in_append,in_map n0 pQ,mem]
  · obtain ⟨T,rfl⟩ := trail_form t
    simp [len]
  · intro a b g
    obtain ⟨j,g|⟨g,k⟩⟩ := live a b g
    · exact .inr ⟨j,.inl (occurs_left g _)⟩
    exact .inl ⟨j,i,.inl ⟨by rw [←g,yu],by rw [←k,xv]⟩⟩
  intro a b g
  exact ⟨i,.inl (occurs_right (occurs_map _ g) _)⟩

theorem same_swap (h : Same a b u v) : Same b a u v := by
  obtain ⟨i,j,h|h⟩ := h
  · exact ⟨i,j,.inr ⟨h.2,h.1⟩⟩
  exact ⟨i,j,.inl ⟨h.2,h.1⟩⟩
theorem same_swap' (h : Same a b u v) : Same a b v u := by
  obtain ⟨i,j,h|h⟩ := h
  · exact ⟨i,j,.inr h⟩
  exact ⟨i,j,.inl h⟩

theorem insert (n0 : 0<n) (l : Loop n d x L y) (h : LiveS d x L y u v)
    (t : Trail n u' Q v') (pu : Per u n) (pv : Per v n) (e : Edge u u' n) (f : Edge v' v n)
    (pQ : ∀ w∈Q, Per w n)
    (sQ : Q.Pairwise (fun v w => ¬Rot v w)) (new : ∀ w∈Q, ¬In L w) :
    ∃ x' L' y', Loop n d x' L' y' ∧ (∀ w, In L' w ↔ In L w ∨ In Q w) ∧
      L.length<L'.length ∧
      (∀ a b, LiveS d x L y a b → Same a b u v ∨ LiveS d x' L' y' a b) ∧
      (∀ a b, Occurs a b Q → LiveS d x' L' y' a b) := by
  rcases h with h|h
  · obtain ⟨x1,L1,y1,l1,mem,len,old,nw⟩ := insert_forward n0 l h t pu pv e f pQ sQ new
    refine ⟨x1,L1,y1,l1,mem,len,?_,fun a b g => .inl (nw a b g)⟩
    rintro a b (g|g)
    · exact (old a b g).imp_right .inl
    exact (old b a g).imp same_swap .inr
  · obtain ⟨x1,L1,y1,l1,mem,len,old,nw⟩ := insert_forward n0 l h (trail_reverse t) pv pu (back f)
      (back e) (fun w hw => pQ w (by simpa using hw))
      (by rw [List.pairwise_reverse]
          exact sQ.imp_of_mem fun ha hb h => not_rot_symm n0 (pQ _ hb) h)
      (fun w hw => new w (by simpa using hw))
    refine ⟨x1,L1,y1,l1,?_,len,?_,fun a b g => .inr (nw b a (occurs_reverse g))⟩
    · intro w; rw [mem]; simp only [In,List.mem_reverse]
    rintro a b (g|g)
    · exact (old a b g).imp same_swap' .inl
    exact (old b a g).imp (fun h => same_swap (same_swap' h)) .inr

theorem occurs_twice (nd : A.Nodup) (h : Occurs a b A) (g : Occurs a v A) : b=v := by
  obtain ⟨L,Q,rfl⟩ := h
  obtain ⟨M,N,e⟩ := g
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp at e; exact e.1
    | cons c M => simp at e nd; grind
  | cons c L ih =>
    cases M with
    | nil => simp at e nd; grind
    | cons r M => simp only [List.cons_append,List.cons.injEq] at e; exact ih (List.nodup_cons.mp nd).2 M e.2
theorem occurs_flip (nd : A.Nodup) (h : Occurs a b A) : ¬Occurs b a A := by
  obtain ⟨L,Q,rfl⟩ := h
  rintro ⟨M,N,e⟩
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp at e nd; grind
    | cons c M => simp at e nd; grind
  | cons c L ih =>
    cases M with
    | nil => simp at e nd; grind
    | cons r M => simp only [List.cons_append,List.cons.injEq] at e; exact ih (List.nodup_cons.mp nd).2 M e.2

theorem sep_eq (n0 : 0<n) (pA : ∀ w∈A, Per w n) (s : A.Pairwise (fun v w => ¬Rot v w))
    (ha : a∈A) (hb : b∈A) (h : R a i=R b j) : a=b := by
  have g : Rot a b := rot_trans ⟨i,rfl⟩ (h ▸ rot_symm n0 (pA b hb) ⟨j,rfl⟩)
  clear h
  induction A with
  | nil => simp at ha
  | cons c A ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp ha with e|h1 <;> rcases List.mem_cons.mp hb with f|h2
    · exact e.trans f.symm
    · exact False.elim (p b h2 (e ▸ g))
    · exact False.elim (p a h1 (f ▸ rot_symm n0 (pA a ha) g))
    exact ih (fun w hw => pA w (List.mem_cons_of_mem _ hw)) q h1 h2
theorem sep_nodup (s : A.Pairwise (fun v w => ¬Rot v w)) : A.Nodup :=
  s.imp fun h e => h ⟨0,by rw [r0,e]⟩

theorem same_occurs (n0 : 0<n) (pA : ∀ w∈A, Per w n) (s : A.Pairwise (fun v w => ¬Rot v w))
    (h : Occurs a b A) (g : Occurs u v A) (e : Same a b u v) : a=u ∧ b=v := by
  obtain ⟨i,j,⟨p,q⟩|⟨p,q⟩⟩ := e
  · exact ⟨sep_eq n0 pA s (occurs_mem h).1 (occurs_mem g).1 p,
      sep_eq n0 pA s (occurs_mem h).2 (occurs_mem g).2 q⟩
  have e1 := sep_eq n0 pA s (occurs_mem h).1 (occurs_mem g).2 p
  have e2 := sep_eq n0 pA s (occurs_mem h).2 (occurs_mem g).1 q
  subst e1 e2
  exact False.elim (occurs_flip (sep_nodup s) h g)

theorem length_bound {α : Type} {A B : List α} (nd : A.Nodup) (s : ∀ x∈A, x∈B) : A.length≤B.length := by
  induction A generalizing B with
  | nil => simp
  | cons c A ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    have m := s c (by simp)
    have h := ih q (B:=B.erase c) (fun x hx => (List.mem_erase_of_ne (by rintro rfl; exact p hx)).mpr
      (s x (by simp [hx])))
    rw [List.length_erase_of_mem m] at h
    have : 0<B.length := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

section System
variable {ι : Type} (rel : W → W → Prop) (dem : W → ι → Prop) (tgt : W → ι → W)
  (ok : W → ι → W → W → Prop) (nice : W → Prop)

/-- Reserved edges of a freshly inserted path Q for the block named Y, entered from X. -/
def Reserve (X Y : W) (Q : List W) (φ : ι → W×W) : Prop :=
  (∀ δ, dem Y δ → ¬rel (tgt Y δ) X → Occurs (φ δ).1 (φ δ).2 Q ∧ ok Y δ (φ δ).1 (φ δ).2) ∧
  ∀ δ ε, dem Y δ → dem Y ε → ¬rel (tgt Y δ) X → ¬rel (tgt Y ε) X → δ≠ε → φ δ≠φ ε

/-- Q runs from beside u to beside v and visits the block of Y once. -/
def Ear (n : Nat) (Y u v : W) (Q : List W) : Prop :=
  ∃ u' v', Trail n u' Q v' ∧ Edge u u' n ∧ Edge v' v n ∧ (∀ w∈Q, Per w n) ∧
    Q.Pairwise (fun v w => ¬Rot v w) ∧ ∀ w, In Q w ↔ rel Y w

structure State (n d : Nat) (x : W) (L : List W) (y : W) (E : W×(ι → W×W) → Prop)
    (a b : W) : Prop where
  loop : Loop n d x L y
  whole : ∀ v w, In L v → rel v w → In L w
  name : ∀ e, E e → In L e.1
  fine : ∀ e, E e → nice e.1
  named : ∀ w, In L w → ∃ e, E e ∧ rel e.1 w
  once : ∀ e f, E e → E f → rel e.1 f.1 → e=f
  live : ∀ e δ, E e → dem e.1 δ → ¬In L (tgt e.1 δ) →
    LiveS d x L y (e.2 δ).1 (e.2 δ).2 ∧ ok e.1 δ (e.2 δ).1 (e.2 δ).2
  apart : ∀ e δ ε, E e → dem e.1 δ → dem e.1 ε → ¬In L (tgt e.1 δ) → ¬In L (tgt e.1 ε) → δ≠ε →
    ¬Same (e.2 δ).1 (e.2 δ).2 (e.2 ε).1 (e.2 ε).2
  /-- the edge from a to b is on the walk and is not reserved -/
  has : In L a
  keep : LiveS d x L y a b
  free : ∀ e δ, E e → dem e.1 δ → ¬In L (tgt e.1 δ) → ¬Same a b (e.2 δ).1 (e.2 δ).2

structure Good (n : Nat) : Prop where
  per : ∀ v w, rel v w → Per v n ∧ Per w n
  refl : ∀ v w, rel v w → rel v v
  symm : ∀ v w, rel v w → rel w v
  trans : ∀ u v w, rel u v → rel v w → rel u w
  rot : ∀ v w i, rel v w → rel v (R w i)
  inside : ∀ X δ u v, ok X δ u v → rel X u ∧ rel X v
  step : ∀ X δ u v, dem X δ → ok X δ u v → ∃ Y Q φ, nice Y ∧ rel (tgt X δ) Y ∧
    Ear rel n Y u v Q ∧ Reserve rel dem tgt ok X Y Q φ

variable {rel dem tgt ok nice}

theorem same_rel (g : Good rel dem tgt ok nice n) {X Y : W} (hu : rel X u) (hv : rel X v)
    (ha : rel Y a) (s : Same a b u v) : rel X Y := by
  obtain ⟨i,j,⟨h,_⟩|⟨h,_⟩⟩ := s
  · have p := g.rot _ _ j hu
    rw [←h] at p
    exact g.trans _ _ _ p (g.symm _ _ (g.rot _ _ i ha))
  have p := g.rot _ _ j hv
  rw [←h] at p
  exact g.trans _ _ _ p (g.symm _ _ (g.rot _ _ i ha))

theorem advance (n0 : 0<n) (g : Good rel dem tgt ok nice n) {E : W×(ι → W×W) → Prop}
    (s : State rel dem tgt ok nice n d x L y E a b) {e : W×(ι → W×W)} {δ : ι} (he : E e)
    (hd : dem e.1 δ) (miss : ¬In L (tgt e.1 δ)) :
    ∃ x' L' y' E', State rel dem tgt ok nice n d x' L' y' E' a b ∧ L.length<L'.length ∧
      ∀ w, In L w → In L' w := by
  obtain ⟨lv,o⟩ := s.live e δ he hd miss
  obtain ⟨Y,Q,φ,nY,ty,⟨u',v',t,e1,e2,pQ,sQ,cov⟩,res,inj⟩ := g.step _ _ _ _ hd o
  have ins := g.inside _ _ _ _ o
  have ry : rel Y Y := g.trans _ _ _ (g.symm _ _ ty) ty
  have ny : ∀ w, rel Y w → ¬In L w := fun w h i =>
    miss (s.whole _ _ i (g.symm _ _ (g.trans _ _ _ ty h)))
  obtain ⟨x1,L1,y1,l1,mem,len,old,nw⟩ := insert n0 s.loop lv t (g.per _ _ ins.1).2 (g.per _ _ ins.2).2
    e1 e2 pQ sQ (fun w hw => ny w ((cov w).mp ⟨w,hw,0,r0 _⟩))
  have iny : ∀ w, In L1 w ↔ In L w ∨ rel Y w := fun w => by rw [mem,cov]
  refine ⟨x1,L1,y1,fun f => E f ∨ f=(Y,φ),⟨l1,?_,?_,?_,?_,?_,?_,?_,
    (iny a).mpr (.inl s.has),(old _ _ s.keep).resolve_left (s.free e δ he hd miss),?_⟩,len,fun w h => (iny w).mpr (.inl h)⟩
  · intro v w hv r
    rcases (iny v).mp hv with h|h
    · exact (iny w).mpr (.inl (s.whole _ _ h r))
    exact (iny w).mpr (.inr (g.trans _ _ _ h r))
  · rintro f (h|rfl)
    · exact (iny _).mpr (.inl (s.name _ h))
    exact (iny _).mpr (.inr ry)
  · rintro f (h|rfl)
    · exact s.fine _ h
    exact nY
  · intro w hw
    rcases (iny w).mp hw with h|h
    · obtain ⟨f,p,q⟩ := s.named w h
      exact ⟨f,.inl p,q⟩
    exact ⟨_,.inr rfl,h⟩
  · rintro f k (hf|rfl) (hk|rfl) r
    · exact s.once _ _ hf hk r
    · exact False.elim (ny _ (g.symm _ _ r) (s.name _ hf))
    · exact False.elim (ny _ r (s.name _ hk))
    rfl
  · rintro f ε (hf|rfl) df mf
    · have mf' : ¬In L (tgt f.1 ε) := fun h => mf ((iny _).mpr (.inl h))
      obtain ⟨l2,o2⟩ := s.live f ε hf df mf'
      refine ⟨(old _ _ l2).resolve_left ?_,o2⟩
      intro sm
      have i2 := g.inside _ _ _ _ o2
      have fe := s.once _ _ he hf (same_rel g ins.1 ins.2 i2.1 sm)
      subst fe
      by_cases c : ε=δ
      · subst c
        exact mf ((iny _).mpr (.inr (g.symm _ _ ty)))
      exact s.apart _ _ _ he df hd mf' miss c sm
    have nr : ¬rel (tgt Y ε) e.1 := fun h => mf ((iny _).mpr (.inl
      (s.whole _ _ (s.name _ he) (g.symm _ _ h))))
    obtain ⟨p,q⟩ := res ε df nr
    exact ⟨nw _ _ p,q⟩
  · rintro f ε η (hf|rfl) d1 d2 m1 m2 ne
    · exact s.apart f ε η hf d1 d2 (fun h => m1 ((iny _).mpr (.inl h)))
        (fun h => m2 ((iny _).mpr (.inl h))) ne
    have nr (ε) (h : ¬In L1 (tgt Y ε)) : ¬rel (tgt Y ε) e.1 := fun r => h ((iny _).mpr (.inl
      (s.whole _ _ (s.name _ he) (g.symm _ _ r))))
    intro sm
    obtain ⟨p,q⟩ := same_occurs n0 pQ sQ (res ε d1 (nr ε m1)).1 (res η d2 (nr η m2)).1 sm
    exact inj ε η d1 d2 (nr _ m1) (nr _ m2) ne (Prod.ext p q)
  rintro f ε (hf|rfl) d1 m1
  · exact s.free f ε hf d1 (fun h => m1 ((iny _).mpr (.inl h)))
  intro sm
  have nr : ¬rel (tgt Y ε) e.1 := fun r => m1 ((iny _).mpr (.inl
    (s.whole _ _ (s.name _ he) (g.symm _ _ r))))
  have i1 := g.inside _ _ _ _ (res ε d1 nr).2
  obtain ⟨f,hf,rf⟩ := s.named a s.has
  exact ny _ (same_rel g i1.1 i1.2 rf sm) (s.name _ hf)

/-- The ordered-detour theorem: some closed walk of whole blocks is closed under contacts. -/
theorem grow (n0 : 0<n) (g : Good rel dem tgt ok nice n) {E : W×(ι → W×W) → Prop}
    (s : State rel dem tgt ok nice n d x L y E a b) :
    ∃ x' L' y', Loop n d x' L' y' ∧ LiveS d x' L' y' a b ∧ (∀ v w, In L' v → rel v w → In L' w) ∧
      (∀ w, In L w → In L' w) ∧
      ∀ w, In L' w → ∃ X, nice X ∧ rel X w ∧ ∀ δ, dem X δ → In L' (tgt X δ) := by
  obtain ⟨U,hU⟩ := RowCell.finite_words n0
  have bound : ∀ {x L y}, Loop n d x L y → L.length≤U.length :=
    fun l => length_bound (sep_nodup l.sep) (fun w hw => hU w (l.per w hw))
  suffices ∀ k x L y E, U.length-L.length=k → State rel dem tgt ok nice n d x L y E a b →
      ∃ x' L' y', Loop n d x' L' y' ∧ LiveS d x' L' y' a b ∧ (∀ v w, In L' v → rel v w → In L' w) ∧
      (∀ w, In L w → In L' w) ∧
      ∀ w, In L' w → ∃ X, nice X ∧ rel X w ∧ ∀ δ, dem X δ → In L' (tgt X δ) from this _ _ _ _ E rfl s
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x L y E hk s
    by_cases h : ∃ e δ, E e ∧ dem e.1 δ ∧ ¬In L (tgt e.1 δ)
    · obtain ⟨e,δ,he,hd,miss⟩ := h
      obtain ⟨x1,L1,y1,E1,s1,len,sub⟩ := advance n0 g s he hd miss
      have b := bound s1.loop
      obtain ⟨x2,L2,y2,l,c,p,q,r⟩ := ih (U.length-L1.length) (by omega) x1 L1 y1 E1 rfl s1
      exact ⟨x2,L2,y2,l,c,p,fun w h => q w (sub w h),r⟩
    refine ⟨x,L,y,s.loop,s.keep,s.whole,fun _ h => h,?_⟩
    intro w hw
    obtain ⟨e,he,r⟩ := s.named w hw
    exact ⟨e.1,s.fine _ he,r,fun δ hd => Classical.byContradiction fun m => h ⟨e,δ,he,hd,m⟩⟩
end System
end Growth
#print axioms Growth.grow

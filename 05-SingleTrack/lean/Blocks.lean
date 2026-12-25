import CellHop
import Select
/-! F1-08. Changing one row, cells up to rotation, and the low chains. -/
namespace Assemble
open DD RowPair LocalCube RowCell Growth Select
open scoped Classical
variable {m p r s q i j t : Nat} {x y z u v w a b c d e X Y : W} {A B L T Q C : List W}

/-- replace row r by w -/
def put (m r : Nat) (w X : W) : W := fun i => if i%m=r then w (i/m) else X i

theorem put_row (mp : 0<m) (sm : s<m) : row m (put m r w X) s=if s=r then w else row m X s := by
  have a (j) : (s+m*j)%m=s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  have b (j) : (s+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  funext j
  by_cases h : s=r
  · simp only [row,put,a,b,if_pos h]
  simp only [row,put,a,if_neg h]
theorem put_same (mp : 0<m) (rm : r<m) : row m (put m r w X) r=w := by rw [put_row mp rm,if_pos rfl]
theorem put_other (mp : 0<m) (sm : s<m) (h : s≠r) : row m (put m r w X) s=row m X s := by
  rw [put_row mp sm,if_neg h]
theorem put_per (mp : 0<m) (pX : Per X (m*p)) (pw : Per w p) : Per (put m r w X) (m*p) := by
  apply per_of_rows mp
  intro s sm; rw [put_row mp sm]; split
  · exact pw
  exact row_per pX s
theorem put_put : put m r w (put m r v X)=put m r w X := by
  funext i; simp only [put]; split <;> simp_all
theorem put_self (mp : 0<m) : put m r (row m X r) X=X := by
  apply word_ext mp; intro s sm; rw [put_row mp sm]; split
  · rename_i h; rw [h]
  rfl
theorem put_cell (mp : 0<m) (pw : Per w p) (h : SameCell m p X Y) :
    SameCell m p (put m r w X) (put m r w Y) := by
  refine ⟨put_per mp h.1 pw,put_per mp h.2.1 pw,fun s sm => ?_⟩
  rw [put_row mp sm,put_row mp sm]; split
  · exact .inl rfl
  exact h.2.2 s sm
theorem put_turn (mp : 0<m) (qm : q<m) (ne : q≠r) :
    put m r w (turn m p q X)=turn m p q (put m r w X) := by
  apply word_ext mp; intro s sm
  rw [put_row mp sm,turn_row mp qm sm,turn_row mp qm sm,put_row mp qm,put_row mp sm,if_neg ne]
  by_cases h : s=r
  · simp [h,Ne.symm ne]
  simp [h]
theorem jump_put (mp : 0<m) (rm : r<m) : jump m p r X=put m r (hop p (row m X r)) X := by
  apply word_ext mp; intro s sm; rw [jump_row mp rm sm,put_row mp sm]
theorem turn_put (mp : 0<m) (rm : r<m) : turn m p r X=put m r (mate p (row m X r)) X := by
  apply word_ext mp; intro s sm; rw [turn_row mp rm sm,put_row mp sm]
theorem put_edge (mp : 0<m) (rm : r<m) (pX : Per X (m*p)) (pw : Per w p) (e : Edge (row m X r) w p) :
    Edge X (put m r w X) (m*p) := by
  apply edge_of_row mp pX (put_per mp pX pw) rm
  · rw [put_same mp rm]; exact e
  intro s sm ne; rw [put_other mp sm ne]

theorem filter_change {f g : Nat → Bool} {L : List Nat} (nd : L.Nodup) (hr : r∈L)
    (h : ∀ s∈L, s≠r → f s=g s) :
    (L.filter f).length+(if g r then 1 else 0)=(L.filter g).length+(if f r then 1 else 0) := by
  induction L with
  | nil => simp at hr
  | cons s L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    by_cases e : s=r
    · subst e
      have : L.filter f=L.filter g := List.filter_congr fun q hq => h q (by simp [hq]) fun k => a (k ▸ hq)
      simp only [List.filter_cons,this]
      cases f s <;> cases g s <;> simp
    have := ih b ((List.mem_cons.mp hr).resolve_left (Ne.symm e)) fun q hq => h q (by simp [hq])
    simp only [List.filter_cons,h s (by simp) e]
    cases g s
    · simpa using this
    simp only [if_true,List.length_cons]; omega
theorem put_height (mp : 0<m) (rm : r<m) : height m p (put m r w X)+(if On m p X r then 1 else 0)=
    height m p X+(if Active p w then 1 else 0) := by
  have h := filter_change (f:=fun s => decide (On m p (put m r w X) s))
    (g:=fun s => decide (On m p X s)) (List.nodup_range (n:=m)) (List.mem_range.mpr rm) (by
      intro s hs ne
      simp only [On,put_other mp (List.mem_range.mp hs) ne])
  simp only [On,put_same mp rm,decide_eq_true_eq] at h ⊢
  exact h

/-- everything used about m and p -/
structure Ctx (m p : Nat) : Prop where
  hp : Prime p
  po : p%2=1
  mp : 0<m
  inj : ∀ x i, 0<height m p x → SameCell m p x (R x i) → R x i=x
theorem Ctx.pp (h : Ctx m p) : 0<p := by have := h.hp.1; omega
theorem Ctx.n0 (h : Ctx m p) : 0<m*p := Nat.mul_pos h.mp h.pp

theorem ctx (hp : Prime p) (po : p%2=1) (k) : Ctx (p^k) p :=
  ⟨hp,po,pow_pos' hp k,fun _ _ h c => cell_inj hp po h c⟩

/-- same cell after a rotation -/
def RC (m p : Nat) (v w : W) : Prop := Per v (m*p) ∧ ∃ i, SameCell m p (R v i) w
theorem RC.of (h : SameCell m p v w) : RC m p v w := ⟨h.1,0,by rw [r0]; exact h⟩
theorem RC.right (h : RC m p v w) : Per w (m*p) := h.2.choose_spec.2.1
theorem RC.symm (k : Ctx m p) (h : RC m p v w) : RC m p w v :=
  ⟨h.right,rot_cell_symm k.hp k.po k.mp h.1 h.2.choose_spec⟩
theorem RC.trans (k : Ctx m p) (h : RC m p u v) (g : RC m p v w) : RC m p u w := by
  obtain ⟨pu,i,a⟩ := h
  obtain ⟨_,j,b⟩ := g
  refine ⟨pu,i+j,?_⟩
  rw [←rr]; exact cell_trans k.hp k.po (cell_rot k.hp k.po k.mp a j) b
theorem RC.refl (px : Per x (m*p)) : RC m p x x := .of (cell_refl px)
theorem RC.rot (px : Per x (m*p)) (i) : RC m p x (R x i) := ⟨px,i,cell_refl (px.rot i)⟩
theorem RC.height (k : Ctx m p) (h : RC m p v w) : height m p v=height m p w := by
  obtain ⟨pv,i,a⟩ := h
  rw [←cell_height k.hp k.po a,height_rot k.hp k.mp pv]

theorem cell_sep (k : Ctx m p) (h0 : 0<height m p x) (t : CellPath m p x y T) :
    T.Pairwise (fun v w => ¬Rot v w) := by
  apply t.2.1.imp_of_mem
  rintro a b ha hb ne ⟨i,rfl⟩
  have ca := (t.2.2 a).mp ha
  have cb := (t.2.2 _).mp hb
  exact ne (k.inj a i (by rw [←cell_height k.hp k.po ca]; exact h0)
    (cell_trans k.hp k.po (cell_symm k.hp k.po ca) cb)).symm
theorem cell_per (t : CellPath m p x y T) : ∀ w∈T, Per w (m*p) := fun w h => ((t.2.2 w).mp h).2.1
theorem cell_in (k : Ctx m p) (px : Per x (m*p)) (t : CellPath m p x y T) : In T w ↔ RC m p x w := by
  constructor
  · rintro ⟨z,hz,i,rfl⟩
    have := (t.2.2 z).mp hz
    exact (RC.of this).trans k (.rot this.2.1 i)
  rintro ⟨_,i,h⟩
  have h2 := cell_symm k.hp k.po h
  obtain ⟨j,g⟩ := rot_cell_symm k.hp k.po k.mp px h
  exact ⟨R w j,(t.2.2 _).mpr (cell_symm k.hp k.po g),rot_symm k.n0 h.2.1 ⟨j,rfl⟩⟩

/-- two different edges of a cell lie on a Hamilton cycle: cut it at the first -/
theorem cell_path_through (k : Ctx m p) (h2 : 2≤height m p x) (h : SameCell m p x w)
    (rm : r<m) (sm : s<m) (hr : On m p x r) (hs : On m p x s)
    (ne1 : (w,turn m p r w)≠(x,turn m p s x)) (ne2 : (w,turn m p r w)≠(turn m p s x,x)) :
    ∃ T, CellPath m p x (turn m p s x) T ∧ Across w (turn m p r w) T := by
  obtain ⟨y,T,t,cl,c1,c2⟩ := cell_cycle k.hp k.po k.mp h2 h rm sm hr hs
  have nx : x≠turn m p s x := by
    obtain ⟨_,_,n,_⟩ := turn_edge k.hp k.po k.mp sm h.1 hs
    intro e; exact n (by rw [←e])
  obtain ⟨S,hS⟩ := trail_form t.1
  have key : ∀ v, Edge x v (m*p) → Occurs x v T → ∃ T', CellPath m p x v T' ∧
      ∀ a b, (Across a b T ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)) → (a,b)≠(x,v) → (a,b)≠(v,x) → Across a b T' := by
    rintro v ev ⟨A,B,e⟩
    have A0 : A=[] := by
      cases A with
      | nil => rfl
      | cons c A =>
        have nd := t.2.1
        rw [hS] at e nd; simp at e nd; rw [e.2] at nd; simp at nd
    subst A0
    simp only [List.nil_append] at e
    have t1 := t.1
    rw [e] at t1
    have t2 := (trail_split (A:=[]) t1).2.2
    have t3 : Trail (m*p) v ((v::B)++[x]) x := link t2 cl (.single _)
    refine ⟨((v::B)++[x]).reverse,⟨trail_reverse t3,?_,?_⟩,?_⟩
    · have nd := t.2.1
      rw [e] at nd
      unfold List.Nodup
      rw [List.pairwise_reverse]
      obtain ⟨p1,p2⟩ := List.nodup_cons.mp nd
      refine List.pairwise_append.mpr ⟨p2.imp fun h => h.symm,by simp,?_⟩
      intro a ha b hb; simp at hb; subst hb; rintro rfl; exact p1 ha
    · intro w; rw [←t.2.2 w,e]; simp only [List.mem_reverse,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro ((h|h)|h) <;> simp [h]
      rintro (h|h|h) <;> simp [h]
    have flip : ∀ {a b}, Across a b ((v::B)++[x]) → Across a b ((v::B)++[x]).reverse := by
      rintro a b (h|h)
      · exact .inr (occurs_reverse h)
      exact .inl (occurs_reverse h)
    have o1 : ∀ {a b}, Occurs a b T → (a,b)≠(x,v) → Occurs a b (v::B) := by
      intro a b h ne
      rw [e] at h
      rcases occurs_append (.single (n:=m*p) x) t2 h with h|⟨h,g⟩|h
      · obtain ⟨L,Q,h⟩ := h
        have := congrArg List.length h; simp at this; omega
      · exact absurd (by rw [h,g]) ne
      exact h
    rintro a b h n1 n2
    apply flip
    rcases h with (h|h)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (occurs_left (o1 h n1) _)
    · exact .inr (occurs_left (o1 h (fun e => n2 (by injection e with p q; rw [p,q]))) _)
    · exact .inr (occurs_joint t2 (.single (n:=m*p) _))
    exact .inl (occurs_joint t2 (.single (n:=m*p) _))
  rcases c2 with (c2|c2)|⟨_,e⟩|⟨_,e⟩
  · obtain ⟨T',p1,p2⟩ := key _ (turn_edge k.hp k.po k.mp sm h.1 hs) c2
    exact ⟨T',p1,p2 _ _ c1 ne1 ne2⟩
  · exfalso
    obtain ⟨A,B,e⟩ := c2
    have nd := t.2.1
    rw [hS] at e nd
    cases A with
    | nil => simp at e; exact nx e.1
    | cons c A => simp at e nd; rw [e.2] at nd; simp at nd
  · subst e
    refine ⟨T,t,?_⟩
    rcases c1 with c1|⟨a,b⟩|⟨a,b⟩
    · exact c1
    · exact absurd (Prod.ext a b) ne1
    exact absurd (Prod.ext a b) ne2
  exact absurd e.symm nx
theorem trail_occ {n : Nat} (t : Trail n x T y) (o : Occurs a b T) : Edge a b n := by
  obtain ⟨A,B,rfl⟩ := o; exact (trail_split t).2.1

theorem cell_edge (k : Ctx m p) (h : SameCell m p a b) (e : Edge a b (m*p)) :
    ∃ s, s<m ∧ On m p a s ∧ b=turn m p s a := by
  obtain ⟨s,sm,es,eq⟩ := row_of_edge k.mp h.1 h.2.1 e
  have ne : row m b s≠row m a s := by
    intro g; rw [g] at es; obtain ⟨_,_,n,_⟩ := es; exact n rfl
  have mt := (h.2.2 s sm).resolve_left ne
  refine ⟨s,sm,?_,?_⟩
  · apply Classical.byContradiction; intro o
    exact ne (mt.trans (mate_const o))
  apply word_ext k.mp; intro t tm
  rw [turn_row k.mp sm tm]; split
  · rename_i g; rw [g]; exact mt
  rename_i g; exact (eq t tm g).symm

theorem cell_length (k : Ctx m p) (px : Per x (m*p)) (t : CellPath m p x y T) :
    2^height m p x≤T.length := by
  have h := length_bound (A:=(points (activeRows m p x) zero).map (pt m p x)) (B:=T) (by
    apply List.pairwise_map.mpr
    exact (points_nodup active_nodup _).imp_of_mem fun ha hb ne e =>
      ne (pt_inj k.hp k.po k.mp (points_face ha) (points_face hb) e)) (by
    intro w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    exact (t.2.2 _).mpr (pt_cell k.hp k.po k.mp px z))
  rwa [List.length_map,points_length] at h

end Assemble

import Low
/-! F1-08. A walk through a chain that contains a named edge of one of its cells, of height 1 or 3. -/
namespace Assemble
open DD RowPair LocalCube RowCell Growth Select
open scoped Classical
variable {m p r s q i j t : Nat} {x y z u v w a b c d e X Y D : W} {A B L T Q C : List W} {nxt : W → W}

/-- carry a turn into any rotated copy -/
theorem move (k : Ctx m p) (px : Per x (m*p)) (rm : r<m) (i) : ∃ s, s<m ∧ (s+i)%m=r ∧
    (On m p (R x i) s ↔ On m p x r) ∧ turn m p s (R x i)=R (turn m p r x) i := by
  obtain ⟨s,sm,e⟩ := rotate_row k.mp rm i
  refine ⟨s,sm,e,by rw [on_rot k px,e],?_⟩
  rw [turn_rot k.hp k.po k.mp px,Nat.add_comm i s]
  congr 1
  funext j; simp only [turn,←e,Nat.mod_mod]

/-- the edge ab, up to rotation and direction, is on Q -/
def Has (a b : W) (Q : List W) : Prop := ∃ i, Across (R a i) (R b i) Q

/-- a walk through the chain of X between the ends of an edge of X, with ab on it -/
def Core (m p : Nat) (C : List W) (nxt : W → W) (X a b : W) : Prop :=
  ∃ z q Q, SameCell m p X z ∧ q<m ∧ On m p X q ∧ Trail (m*p) z Q (turn m p q z) ∧
    (∀ w∈Q, Per w (m*p)) ∧ Q.Pairwise (fun v w => ¬Rot v w) ∧ (∀ w, In Q w ↔ Desc m p C nxt X w) ∧
    Has a b Q

theorem turn_ne (k : Ctx m p) (qm : q<m) (sm : s<m) (os : On m p x s) (ne : s≠q) :
    turn m p q x≠turn m p s x ∧ x≠turn m p s x := by
  have n := mate_ne k.hp k.po os
  constructor <;> intro e <;> have := congrArg (fun w => row m w s) e <;> dsimp only at this
  · rw [turn_row k.mp qm sm,turn_row k.mp sm sm,if_neg ne,if_pos rfl] at this
    exact n this.symm
  rw [turn_row k.mp sm sm,if_pos rfl] at this
  exact n this.symm

/-- one step up the chain; at the top the reserved edges come from T -/
theorem core_step (k : Ctx m p) (ch : Chain m p C nxt) {h : Nat} (hX : height m p X=h+1) (h4 : h+1≤4)
    (pX : Per X (m*p)) (pD : Per D (m*p)) (hD : height m p D=h) (h1 : 1≤h)
    (nD : nxt (rep m p C D)=rep m p C X)
    (core : ∀ D', Per D' (m*p) → rep m p C D'=rep m p C D → height m p D'=h → Core m p C nxt D' a b) :
    ∃ u s T L e0, SameCell m p X u ∧ s<m ∧ On m p X s ∧ CellPath m p u (turn m p s u) T ∧
      Trail (m*p) u L (turn m p s u) ∧ (∀ w∈L, Per w (m*p)) ∧ L.Pairwise (fun v w => ¬Rot v w) ∧
      (∀ w, In L w ↔ Desc m p C nxt X w) ∧ (∀ a b, Occurs a b T → (a,b)≠e0 → Occurs a b L) ∧
      Has a b L := by
  obtain ⟨D',r,ρ,pD',hD',repD,rm,off,lift⟩ := frame k ch hX h4 pX pD hD h1 nD
  have nD' : nxt (rep m p C D')=rep m p C X := by rw [repD,nD]
  obtain ⟨z,q,Q,cz,qm,oq,h1',h2',h3',h4',i,h5'⟩ := core D' pD' repD hD'
  have qr : q≠r := fun e => off (e ▸ oq)
  have cZ := (lift z cz).1
  have oZ : On m p (put m r ρ z) q := by
    unfold On; rw [put_other k.mp qm qr]; exact (cell_on k.hp k.po cz qm).mp oq
  have oX := (cell_on k.hp k.po cZ qm).mpr oZ
  obtain ⟨s,sm,os,sq⟩ := two_rows (show 2≤height m p X by omega) qm oX
  obtain ⟨n1,n2⟩ := turn_ne (x:=put m r ρ z) k qm sm ((cell_on k.hp k.po cZ sm).mp os) sq
  obtain ⟨T,L,e0,a1,a2,a3,a4,a5,a6,a7⟩ := climb k ch hX h4 pX pD' hD' h1 nD' off lift cz qm oq h1'
    h2' h3' h4' cZ sm os (fun e => n1 (Prod.mk.inj e).2) (fun e => n2 (Prod.mk.inj e).1)
  refine ⟨_,s,T,L,e0,cZ,sm,os,a1,a2,a3,a4,a5,a6,i,?_⟩
  rcases h5' with h|h
  · exact a7 _ _ h
  exact (a7 _ _ h).symm

/-- A closed walk opened at another edge. -/
theorem recut {n : Nat} (t : Trail n x L y) (cl : Edge y x n) (o : Occurs c d L)
    (sL : L.Pairwise (fun v w => ¬Rot v w)) (n0 : 0<n) (pL : ∀ w∈L, Per w n) :
    ∃ Q, Trail n d Q c ∧ (∀ w, w∈Q ↔ w∈L) ∧ Q.Pairwise (fun v w => ¬Rot v w) ∧ Occurs y x Q := by
  obtain ⟨A,B,rfl⟩ := o
  obtain ⟨t1,_,t2⟩ := trail_split t
  have eq : A++c::d::B=(A++[c])++(d::B) := by simp
  refine ⟨(d::B)++(A++[c]),link t2 cl t1,fun w => ?_,?_,occurs_joint t2 t1⟩
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ((h|h)|h|h) <;> simp [h]
    rintro (h|h|h|h) <;> simp [h]
  rw [eq,List.pairwise_append] at sL
  refine List.pairwise_append.mpr ⟨sL.2.1,sL.1,fun v hv w hw => ?_⟩
  exact not_rot_symm n0 (pL _ (by simp at hv ⊢; grind)) (sL.2.2 w hw v hv)

/-- height one: the cell is the edge itself -/
theorem core_one (k : Ctx m p) (ch : Chain m p C nxt) (pX : Per X (m*p)) (hX : height m p X=1)
    (qm : q<m) (oq : On m p a q) (g : SameCell m p X (R a i)) (pa : Per a (m*p)) :
    Core m p C nxt X a (turn m p q a) := by
  obtain ⟨s,sm,_,os,e⟩ := move k pa qm i
  have os := os.mpr oq
  have oX := (cell_on k.hp k.po g sm).mpr os
  obtain ⟨β,_,none,_,ear⟩ := low k ch 1 X hX (by omega) (by omega) pX X X
  obtain ⟨T,Q,_,t,_,_,_,cov,_⟩ := ear (R a i) s g sm oX (none rfl _ _)
  have ed := turn_edge k.hp k.po k.mp sm g.2.1 os
  have mem : ∀ w, w∈[R a i,turn m p s (R a i)] ↔ SameCell m p (R a i) w := by
    intro w
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact cell_refl g.2.1
      exact turn_cell k.hp k.po k.mp sm g.2.1
    intro h
    have others : ∀ r, r<m → r≠s → ¬On m p (R a i) r := by
      intro r rm rs o
      have := length_bound (A:=[r,s]) (B:=activeRows m p (R a i)) (by simp [rs]) (by
        intro x hx; simp at hx
        rcases hx with rfl|rfl
        · exact mem_active.mpr ⟨rm,o⟩
        exact mem_active.mpr ⟨sm,os⟩)
      have h1 := cell_height k.hp k.po g
      rw [hX] at h1; unfold height at h1; simp only [List.length_cons,List.length_nil] at this; omega
    rcases h.2.2 s sm with e|e
    · left
      apply word_ext k.mp; intro r rm
      by_cases rs : r=s
      · rw [rs,e]
      rcases h.2.2 r rm with e|e
      · exact e
      rw [e,mate_const (others r rm rs)]
    right
    apply word_ext k.mp; intro r rm
    rw [turn_row k.mp sm rm]
    split
    · rename_i rs; rw [rs,e]
    rename_i rs
    rcases h.2.2 r rm with e|e
    · exact e
    rw [e,mate_const (others r rm rs)]
  have cp : CellPath m p (R a i) (turn m p s (R a i)) [R a i,turn m p s (R a i)] := by
    refine ⟨.step ed (.single _),?_,mem⟩
    obtain ⟨_,_,n,_⟩ := ed
    have : R a i≠turn m p s (R a i) := fun e => n (by rw [←e])
    simp [this]
  refine ⟨R a i,s,_,g,sm,oX,cp.1,cell_per cp,cell_sep k (by rw [←cell_height k.hp k.po g]; omega) cp,?_,
    i,.inl ⟨[],[],by rw [←e]; rfl⟩⟩
  intro w
  rw [cell_in k g.2.1 cp]
  have X0 : 0<height m p X := by omega
  constructor
  · intro h
    have h := (RC.of g).trans k h
    exact ⟨h.right,by rw [←h.height k]; exact X0,0,by rw [h.height k]; rfl,(rep_eq k ch.sys h X0).symm⟩
  rintro ⟨pw,hw,j,a,b⟩
  cases j with
  | zero => exact ((RC.of g).symm k).trans k (rep_rc k ch.sys pX pw X0 hw b.symm)
  | succ j => omega

/-- height three: a closed walk with the edge as closing edge, opened elsewhere -/
theorem core_three (k : Ctx m p) (ch : Chain m p C nxt) (pX : Per X (m*p)) (hX : height m p X=3)
    (qm : q<m) (oq : On m p a q) (g : SameCell m p X (R a i)) (pa : Per a (m*p)) :
    Core m p C nxt X a (turn m p q a) := by
  obtain ⟨s,sm,_,os,e⟩ := move k pa qm i
  have os := os.mpr oq
  have oX := (cell_on k.hp k.po g sm).mpr os
  obtain ⟨β,_,_,none,ear⟩ := low k ch 3 X hX (by omega) (by omega) pX (R a i) (turn m p s (R a i))
  obtain ⟨T,Q,e0,t,h1,h2,h3,h4,h5⟩ := ear (R a i) s g sm oX (none (by omega))
  have len := cell_length k g.2.1 t
  rw [←cell_height k.hp k.po g,hX] at len
  obtain ⟨f,hf,_,ne⟩ := fresh (Y:=pairs T) (used:=[e0]) (R:=fun _ => True) (pairs_nodup t.2.1) (by
    rw [all_count,pairs_length]; simp only [List.length_cons,List.length_nil]; omega)
  obtain ⟨c,d⟩ := f
  have oc := mem_pairs.mp hf
  have oc2 := h5 _ _ oc (by simpa using ne)
  obtain ⟨Q',r1,r2,r3,r4⟩ := recut h1 (back (turn_edge k.hp k.po k.mp sm g.2.1 os)) oc2 h3 k.n0 h2
  have cc := (t.2.2 _).mp (occurs_mem oc).1
  have cd := (t.2.2 _).mp (occurs_mem oc).2
  obtain ⟨l,lm,ol,el⟩ := cell_edge k (cell_trans k.hp k.po (cell_symm k.hp k.po cd) cc)
    (back (trail_occ t.1 oc))
  have cX := cell_trans k.hp k.po g cd
  rw [el] at r1
  refine ⟨d,l,Q',cX,lm,(cell_on k.hp k.po cX lm).mpr ol,r1,fun w hw => h2 w ((r2 w).mp hw),r3,?_,
    i,.inr (by rw [←e]; exact r4)⟩
  intro w; rw [←h4]; simp only [In,r2]

theorem core_up (k : Ctx m p) (ch : Chain m p C nxt) (pa : Per a (m*p)) (ha : height m p a=t)
    (ht : t=1 ∨ t=3) (qm : q<m) (oq : On m p a q) : ∀ j X, Per X (m*p) → height m p X=t+j → t+j≤3 →
    it nxt j (rep m p C a)=rep m p C X → Core m p C nxt X a (turn m p q a) := by
  intro j
  induction j with
  | zero =>
    intro X pX hX _ e
    obtain ⟨_,i,g⟩ := rep_rc k ch.sys pa pX (by omega) (by omega) e
    have g := cell_symm k.hp k.po g
    rcases ht with rfl|rfl
    · exact core_one k ch pX hX qm oq g pa
    exact core_three k ch pX hX qm oq g pa
  | succ j ih =>
    intro X pX hX l e
    obtain ⟨aC,ra⟩ := rep_spec ch.sys pa (by omega)
    obtain ⟨g1,g2⟩ := it_spec ch aC j (by rw [ra.height k]; omega)
    rw [ra.height k,ha] at g2
    obtain ⟨u,s,_,L,_,h1,h2,h3,_,h5,h6,h7,h8,_,h9⟩ := core_step k ch (h:=t+j) (by omega) (by omega) pX
      (ch.sys.1 _ g1).1 g2 (by omega) (by rw [rep_mem k ch.sys g1]; exact e)
      (fun D' p1 p2 p3 => ih D' p1 p3 (by omega) (by rw [p2,rep_mem k ch.sys g1]))
    exact ⟨u,s,L,h1,h2,h3,h5,h6,h7,h8,h9⟩

/-- the whole chain above a cell of height 1 or 3 -/
theorem core_top (k : Ctx m p) (ch : Chain m p C nxt) (pa : Per a (m*p)) (ha : height m p a=t)
    (ht : t=1 ∨ t=3) (qm : q<m) (oq : On m p a q) :
    ∃ u s T L e0, height m p u=4 ∧ s<m ∧ On m p u s ∧ CellPath m p u (turn m p s u) T ∧
      Trail (m*p) u L (turn m p s u) ∧ (∀ w∈L, Per w (m*p)) ∧ L.Pairwise (fun v w => ¬Rot v w) ∧
      (∀ w, In L w ↔ Desc m p C nxt u w) ∧ (∀ a b, Occurs a b T → (a,b)≠e0 → Occurs a b L) ∧
      Has a (turn m p q a) L := by
  obtain ⟨aC,ra⟩ := rep_spec ch.sys pa (by omega)
  obtain ⟨g1,g2⟩ := it_spec ch aC (3-t) (by rw [ra.height k]; omega)
  obtain ⟨g3,g4⟩ := it_spec ch aC (3-t+1) (by rw [ra.height k]; omega)
  rw [ra.height k,ha] at g2 g4
  obtain ⟨u,s,T,L,e0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := core_step k ch (h:=3) (by rw [g4]; omega)
    (by omega) (ch.sys.1 _ g3).1 (ch.sys.1 _ g1).1 (by rw [g2]; omega) (by omega)
    (by rw [rep_mem k ch.sys g1,rep_mem k ch.sys g3]; rfl)
    (fun D' p1 p2 p3 => core_up k ch pa ha ht qm oq (3-t) D' p1 (by omega) (by omega)
      (by rw [p2,rep_mem k ch.sys g1]))
  have hu := cell_height k.hp k.po h1
  refine ⟨u,s,T,L,e0,by rw [←hu,g4]; omega,h2,(cell_on k.hp k.po h1 h2).mp h3,h4,h5,h6,h7,?_,h9,h10⟩
  intro w
  rw [h8,Desc,Desc,hu,rep_eq k ch.sys (.of h1) (by rw [g4]; omega)]
end Assemble
#print axioms Assemble.core_top

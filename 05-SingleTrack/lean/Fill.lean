import Keep
/-! F1-08. Contacts of a cell, their reserved edges, and the insertion step. -/
namespace Assemble
open DD RowPair LocalCube RowCell Growth Select
open scoped Classical
variable {m p r s q i j t : Nat} {x y z u v w a b c d e X Y D : W} {A B L T Q C : List W} {nxt : W → W}

noncomputable def tp (m p : Nat) (C : List W) (nxt : W → W) (v : W) : W :=
  it nxt (4-height m p v) (rep m p C v)
/-- same block: one cell of height ≥ 5, or one whole chain, up to rotation -/
def rel (m p : Nat) (C : List W) (nxt : W → W) (v w : W) : Prop :=
  Per v (m*p) ∧ Per w (m*p) ∧ 0<height m p v ∧ 0<height m p w ∧ tp m p C nxt v=tp m p C nxt w

theorem rel_symm (h : rel m p C nxt v w) : rel m p C nxt w v :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.symm⟩
theorem rel_trans (h : rel m p C nxt u v) (g : rel m p C nxt v w) : rel m p C nxt u w :=
  ⟨h.1,g.2.1,h.2.2.1,g.2.2.2.1,h.2.2.2.2.trans g.2.2.2.2⟩
theorem rel_rc (k : Ctx m p) (ch : Chain m p C nxt) (h : RC m p v w) (v0 : 0<height m p v) :
    rel m p C nxt v w := by
  have e := h.height k
  exact ⟨h.1,h.right,v0,by omega,by rw [tp,tp,e,rep_eq k ch.sys h v0]⟩
theorem tp_height (k : Ctx m p) (ch : Chain m p C nxt) (pw : Per w (m*p)) (h : 0<height m p w)
    (l : height m p w≤4) : height m p (tp m p C nxt w)=4 := by
  obtain ⟨a,b⟩ := rep_spec ch.sys pw h
  have := (it_spec ch a (4-height m p w) (by rw [b.height k]; omega)).2
  rw [tp,this,b.height k]; omega
theorem tp_high (h : 4≤height m p w) : tp m p C nxt w=rep m p C w := by
  rw [tp,show 4-height m p w=0 by omega]; rfl
theorem rel_high (k : Ctx m p) (ch : Chain m p C nxt) (h : 5≤height m p Y) (r : rel m p C nxt Y w) :
    RC m p Y w := by
  obtain ⟨pY,pw,Y0,w0,e⟩ := r
  rw [tp_high (by omega)] at e
  by_cases l : height m p w≤4
  · have a := tp_height k ch pw w0 l
    rw [←e,(rep_spec ch.sys pY Y0).2.height k] at a; omega
  rw [tp_high (by omega)] at e
  exact rep_rc k ch.sys pY pw Y0 w0 e
theorem rel_desc (k : Ctx m p) (ch : Chain m p C nxt) (pY : Per Y (m*p)) (h : height m p Y=4) :
    Desc m p C nxt Y w ↔ rel m p C nxt Y w := by
  constructor
  · rintro ⟨pw,w0,i,a,b⟩
    refine ⟨pY,pw,by omega,w0,?_⟩
    rw [tp_high (by omega),←b,tp,show 4-height m p w=i by omega]
  rintro ⟨_,pw,_,w0,e⟩
  rw [tp_high (by omega)] at e
  by_cases l : height m p w≤4
  · exact ⟨pw,w0,4-height m p w,by omega,e.symm⟩
  rw [tp_high (by omega)] at e
  have := (rep_rc k ch.sys pY pw (by omega) w0 e).height k
  omega

def Enter (m p : Nat) (C : List W) (nxt : W → W) (Y : W) (q : Nat) : Prop :=
  height m p Y=4 → LowEar m p C nxt Y Y (turn m p q Y)

/-- (r,w) raises the height: row r of X is constant and w hops to it -/
def Up (m p : Nat) (X : W) (δ : Nat×W) : Prop :=
  δ.1<m ∧ ¬On m p X δ.1 ∧ Active p δ.2 ∧ hop p δ.2=row m X δ.1
/-- one chosen upward contact -/
noncomputable def rise (m p : Nat) (X : W) : Nat×W :=
  if h : ∃ δ, Up m p X δ then Classical.choose h else (0,zero)
/-- contact (r,w): put the value w in row r. All downward contacts at height ≥ 5, one upward contact
    at height ≥ 4, all upward contacts at height m-1. -/
def dem (m p : Nat) (X : W) (δ : Nat×W) : Prop := δ.1<m ∧
  ((5≤height m p X ∧ On m p X δ.1 ∧ (δ.2=hop p (row m X δ.1) ∨ δ.2=hop p (mate p (row m X δ.1)))) ∨
   ((height m p X+1=m ∨ (4≤height m p X ∧ δ=rise m p X)) ∧ ¬On m p X δ.1 ∧ Active p δ.2 ∧ hop p δ.2=row m X δ.1))
def tgt (m : Nat) (X : W) (δ : Nat×W) : W := put m δ.1 δ.2 X
def ok (m p : Nat) (C : List W) (nxt : W → W) (X : W) (δ : Nat×W) (u v : W) : Prop :=
  SameCell m p X u ∧ ∃ q, q<m ∧ q≠δ.1 ∧ On m p X q ∧ v=turn m p q u ∧ Edge (row m u δ.1) δ.2 p ∧
    Per δ.2 p ∧ Enter m p C nxt (put m δ.1 δ.2 u) q

/-- the edges of a low target that may not be used: at most one -/
theorem enter_rare (k : Ctx m p) (ch : Chain m p C nxt) (pD : Per D (m*p)) :
    ∃ β : W → W → Prop, (∀ a b c d, β a b → β c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∧
      ∀ u s, SameCell m p D u → s<m → On m p u s → ¬Enter m p C nxt u s → β u (turn m p s u) := by
  by_cases h : height m p D=4
  · obtain ⟨β,a,_,_,b⟩ := low k ch 4 D h (by omega) (by omega) pD D D
    refine ⟨β,a,fun u s cu sm os ne => Classical.byContradiction fun nb => ne fun _ => ?_⟩
    obtain ⟨T,Q,e0,p1,p2,p3,p4,p5,p6⟩ := b u s cu sm ((cell_on k.hp k.po cu sm).mpr os) nb
    refine ⟨T,Q,e0,p1,p2,p3,p4,fun w => ?_,p6⟩
    rw [p5,Desc,Desc,cell_height k.hp k.po cu,rep_eq k ch.sys (.of cu) (by omega)]
  exact ⟨fun _ _ => False,by simp,fun u s cu _ _ ne => ne fun g =>
    absurd (by rw [cell_height k.hp k.po cu]; exact g) h⟩

theorem off_unique (h : height m p X+1=m) (rm : r<m) (sm : s<m) (hr : ¬On m p X r) (hs : ¬On m p X s) :
    r=s := by
  apply Classical.byContradiction; intro ne
  have l := length_bound (A:=r::s::activeRows m p X) (B:=List.range m) (by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun g => hs (mem_active.mp g).2,active_nodup⟩⟩
    intro g; rcases List.mem_cons.mp g with g|g
    · exact ne g
    exact hr (mem_active.mp g).2) (by
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · simpa
    · simpa
    simpa using (mem_active.mp hx).1)
  simp only [List.length_cons,List.length_range] at l
  unfold height at h; omega

theorem hop_distinct (k : Ctx m p) (a : Active p x) : hop p x≠hop p (mate p x) := by
  intro e
  have h1 := flip_parity (hop_edge k.hp a)
  have h2 := flip_parity (hop_edge k.hp ((mate_active k.hp k.po x).mpr a))
  have h3 := mate_parity k.hp k.po a
  rw [←e] at h2
  revert h1 h2 h3; cases P x p <;> cases P (hop p x) p <;> cases P (mate p x) p <;> decide

/-- number of upward contacts -/
noncomputable def ups (m p : Nat) (X : W) : Nat := if height m p X+1=m then p else 1

/-- index of an upward contact -/
theorem up_index (k : Ctx m p) (pX : Per X (m*p)) : ∃ ix : Nat×W → Nat,
    (∀ δ, dem m p X δ → ¬On m p X δ.1 → ix δ<ups m p X) ∧
    ∀ δ ε, dem m p X δ → ¬On m p X δ.1 → dem m p X ε → ¬On m p X ε.1 → ix δ=ix ε → δ=ε := by
  have up : ∀ {δ}, dem m p X δ → ¬On m p X δ.1 → (height m p X+1=m ∨ (4≤height m p X ∧ δ=rise m p X)) ∧
      Active p δ.2 ∧ hop p δ.2=row m X δ.1 := by
    intro δ h o
    rcases h.2 with h|h
    · exact absurd h.2.1 o
    exact ⟨h.1,h.2.2⟩
  by_cases hh : ¬height m p X+1=m
  · refine ⟨fun _ => 0,fun _ _ _ => by simp [ups,hh],fun δ ε h o h' o' _ => ?_⟩
    rw [((up h o).1.resolve_left hh).2,((up h' o').1.resolve_left hh).2]
  have hh := Classical.not_not.mp hh
  by_cases ex : ∃ r, r<m ∧ ¬On m p X r
  · obtain ⟨r0,rm0,h0⟩ := ex
    have pr := row_per pX r0
    have cc : Constant (row m X r0) := Classical.byContradiction fun g => h0 ⟨pr,g⟩
    obtain ⟨w0,_,_,fib⟩ := hop_fibre k.hp k.po pr cc
    refine ⟨fun δ => if g : ∃ i, i<p ∧ δ.2=R w0 i then Classical.choose g else 0,?_,?_⟩
    · intro δ h o
      obtain ⟨_,a,b⟩ := up h o
      rw [off_unique hh h.1 rm0 o h0] at b
      have g := fib _ a b
      simp only [ups,if_pos hh,dif_pos g]; exact (Classical.choose_spec g).1
    intro δ ε h o h' o' e
    obtain ⟨_,a,b⟩ := up h o
    obtain ⟨_,a',b'⟩ := up h' o'
    have r1 := off_unique hh h.1 rm0 o h0
    have r2 := off_unique hh h'.1 rm0 o' h0
    rw [r1] at b; rw [r2] at b'
    have g := fib _ a b
    have g' := fib _ a' b'
    simp only [dif_pos g,dif_pos g'] at e
    have h1 := (Classical.choose_spec g).2
    have h2 := (Classical.choose_spec g').2
    rw [e] at h1; exact Prod.ext (r1.trans r2.symm) (h1.trans h2.symm)
  exact ⟨fun _ => 0,fun δ h o => False.elim (ex ⟨_,h.1,o⟩),fun δ _ h o => False.elim (ex ⟨_,h.1,o⟩)⟩

theorem dem_cell (h : SameCell m p X u) {δ : Nat×W} (o : dem m p X δ) (off : ¬On m p X δ.1) :
    row m u δ.1=row m X δ.1 := by
  rcases h.2.2 _ o.1 with e|e
  · exact e
  rw [e]; exact mate_const off

theorem power_room : ∀ t p, 5≤t → p≤t+1 → 2*t+p+1≤2^t := by
  intro t p h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro hp
  have : 3*(5+k)+2≤2^(5+k) := by
    clear hp
    induction k with
    | zero => decide
    | succ k ih => have := ih (by omega); rw [show 5+(k+1)=5+k+1 by omega,Nat.pow_succ]; omega
  omega

/-- A path through a cell of height at least five with one reserved edge for every contact. -/
theorem fill (k : Ctx m p) (ch : Chain m p C nxt) (pm : p≤m) (pY : Per Y (m*p)) (h5 : 5≤height m p Y)
    (qm : q<m) (oq : On m p Y q) : ∃ T, ∃ Φ : Nat×W → W×W, CellPath m p Y (turn m p q Y) T ∧
      (∀ δ, dem m p Y δ → Occurs (Φ δ).1 (Φ δ).2 T ∧ ok m p C nxt Y δ (Φ δ).1 (Φ δ).2) ∧
      ∀ δ ε, dem m p Y δ → dem m p Y ε → δ≠ε → Φ δ≠Φ ε := by
  let I := activeRows m p Y
  let E := pt m p Y
  have cE (z) : SameCell m p Y (E z) := pt_cell k.hp k.po k.mp pY z
  let bad : Nat×Bool → W×W → Prop := fun δ e => δ.1<m ∧ Face I zero e.1 ∧ Face I zero e.2 ∧ e.1 δ.1=δ.2 ∧
    ∃ s, s<m ∧ s≠δ.1 ∧ On m p Y s ∧ E e.2=turn m p s (E e.1) ∧
      ¬Enter m p C nxt (put m δ.1 (hop p (row m (E e.1) δ.1)) (E e.1)) s
  have rare : Rare bad := by
    rintro ⟨r,c⟩ ⟨e1,e2⟩ ⟨f1,f2⟩ ⟨rm,fe1,fe2,ec,s,sm,sr,os,he,ne⟩ ⟨_,ff1,ff2,fc,t,tm,tr,ot,hf,nf⟩
    simp only at *
    have rows : row m (E e1) r=row m (E f1) r := by
      simp only [E]; rw [pt_row k.mp rm,pt_row k.mp rm,ec,fc]
    let w := hop p (row m (E e1) r)
    have pw : Per w p := hop_per k.hp (row_per (cE e1).2.1 r)
    have g1 : SameCell m p (put m r w (E e1)) (put m r w (E f1)) :=
      put_cell k.mp pw (cell_trans k.hp k.po (cell_symm k.hp k.po (cE e1)) (cE f1))
    obtain ⟨β,ra,al⟩ := enter_rare k ch (D:=put m r w (E e1)) (put_per k.mp (cE e1).2.1 pw)
    have on (z s) (sm : s<m) (sr : s≠r) (os : On m p Y s) : On m p (put m r w (E z)) s := by
      unfold On; rw [put_other k.mp sm sr]; exact (cell_on k.hp k.po (cE z) sm).mp os
    have b1 := al _ s (cell_refl (put_per k.mp (cE e1).2.1 pw)) sm (on _ s sm sr os) ne
    have b2 := al _ t g1 tm (on _ t tm tr ot) (by rw [←rows] at nf; exact nf)
    rw [←put_turn k.mp sm sr,←he] at b1
    rw [←put_turn k.mp tm tr,←hf] at b2
    have rowsE : row m (E e2) r=row m (E e1) r := by
      rw [he,turn_row k.mp sm rm,if_neg (Ne.symm sr)]
    have rowsF : row m (E f2) r=row m (E e1) r := by
      rw [hf,turn_row k.mp tm rm,if_neg (Ne.symm tr),rows]
    have can : ∀ {z z'}, Face I zero z → Face I zero z' → row m (E z) r=row m (E z') r →
        put m r w (E z)=put m r w (E z') → z=z' := by
      intro z z' f f' h e
      have := congrArg (put m r (row m (E z) r)) e
      rw [put_put,put_put,put_self k.mp,h,put_self k.mp] at this
      exact pt_inj k.hp k.po k.mp f f' this
    rcases ra _ _ _ _ b1 b2 with ⟨a,b⟩|⟨a,b⟩
    · exact .inl (Prod.ext (can fe1 ff1 rows a) (can fe2 ff2 (rowsE.trans rowsF.symm) b))
    exact .inr (Prod.ext (can fe1 ff2 rowsF.symm a) (can fe2 ff1 (rowsE.trans rows) b))
  have hI : I.length=height m p Y := rfl
  obtain ⟨B,φ,ψ,sg,f1,f2,g1,g2⟩ := select (n:=m) (I:=I) (j:=q) (K:=ups m p Y)
    active_nodup (fun i hi => (mem_active.mp hi).1) (by omega) (mem_active.mpr ⟨qm,oq⟩) rare (by
      rw [hI]; unfold ups; split
      · exact power_room _ _ h5 (by omega)
      exact power_room _ 1 h5 (by omega)) zero
  have path := segment_cell k.hp k.po k.mp pY (fun _ _ => rfl) sg
  rw [pt_zero,pt_change k.mp qm k.hp k.po,pt_zero] at path
  obtain ⟨ix,hix⟩ := up_index k pY
  have inB : ∀ {e : W×W}, Occurs e.1 e.2 B → Face I zero e.1 ∧ Face I zero e.2 := fun h =>
    ⟨(sg.2.2 _).mp (occurs_mem h).1,(sg.2.2 _).mp (occurs_mem h).2⟩
  let Ψ : Nat×W → W×W := fun δ => if On m p Y δ.1 then φ (δ.1,decide (δ.2≠hop p (row m Y δ.1))) else ψ (ix δ)
  have occ : ∀ δ, dem m p Y δ → Occurs (Ψ δ).1 (Ψ δ).2 B := by
    intro δ hd
    by_cases o : On m p Y δ.1
    · simp only [Ψ,if_pos o]; exact (f1 _ (mem_active.mpr ⟨hd.1,o⟩) _).1
    rcases hd.2 with h|h
    · exact absurd h.2.1 o
    simp only [Ψ,if_neg o]
    exact (g1 _ (hix.1 δ hd o)).1
  refine ⟨B.map E,fun δ => (E (Ψ δ).1,E (Ψ δ).2),path,?_,?_⟩
  · intro δ hd
    have oc := occ δ hd
    have ocE := occurs_map E oc
    obtain ⟨F1,F2⟩ := inB oc
    refine ⟨ocE,cE _,?_⟩
    obtain ⟨s,sm,os,es⟩ := cell_edge k (cell_trans k.hp k.po (cell_symm k.hp k.po (cE _)) (cE _))
      (trail_occ path.1 ocE)
    have os' := (cell_on k.hp k.po (cE _) sm).mpr os
    by_cases o : On m p Y δ.1
    · have hd2 : δ.2=hop p (row m Y δ.1) ∨ δ.2=hop p (mate p (row m Y δ.1)) := by
        rcases hd.2 with h|h
        · exact h.2.2
        exact absurd o h.2.1
      obtain ⟨_,c1,c2,nb⟩ := f1 _ (mem_active.mpr ⟨hd.1,o⟩) (decide (δ.2≠hop p (row m Y δ.1)))
      have eΨ : Ψ δ=φ (δ.1,decide (δ.2≠hop p (row m Y δ.1))) := if_pos o
      rw [←eΨ] at c1 c2 nb
      have rowu : hop p (row m (E (Ψ δ).1) δ.1)=δ.2 := by
        simp only [E]; rw [pt_row k.mp hd.1,c1]
        by_cases g : δ.2=hop p (row m Y δ.1)
        · simp [g]
        rw [decide_eq_true (show δ.2≠hop p (row m Y δ.1) from g),if_pos rfl]
        exact (hd2.resolve_left g).symm
      have sr : s≠δ.1 := by
        intro e; subst e
        have a1 := congrArg (fun w => row m w δ.1) es
        simp only [turn_row k.mp sm sm,if_true] at a1
        simp only [E] at a1
        rw [pt_row k.mp sm,pt_row k.mp sm,c1,c2] at a1
        have := mate_ne k.hp k.po (x:=if decide (δ.2≠hop p (row m Y δ.1))=true then mate p (row m Y δ.1) else row m Y δ.1)
          (by split
              · exact (mate_active k.hp k.po _).mpr o
              exact o)
        exact this a1.symm
      have au : Active p (row m (E (Ψ δ).1) δ.1) := (cell_on k.hp k.po (cE _) hd.1).mp o
      refine ⟨s,sm,sr,os',es,by rw [←rowu]; exact hop_edge k.hp au,by rw [←rowu]; exact hop_per k.hp au.1,?_⟩
      apply Classical.byContradiction; intro ne
      exact nb ⟨hd.1,F1,F2,c1,s,sm,sr,os',es,by rw [rowu]; exact ne⟩
    rcases hd.2 with h|h
    · exact absurd h.2.1 o
    have ro := dem_cell (cE (Ψ δ).1) hd o
    refine ⟨s,sm,fun e => o (e ▸ os'),os',es,?_,h.2.2.1.1,?_⟩
    · rw [ro,←h.2.2.2]; exact back (hop_edge k.hp h.2.2.1)
    intro h4
    have := put_height (p:=p) (w:=δ.2) (X:=E (Ψ δ).1) k.mp hd.1
    rw [h4,if_pos h.2.2.1,←cell_height k.hp k.po (cE _),if_neg (by
      rw [←cell_on k.hp k.po (cE _) hd.1]; exact o)] at this
    omega
  intro δ ε hd he ne e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  obtain ⟨F1,F2⟩ := inB (occ δ hd)
  obtain ⟨G1,G2⟩ := inB (occ ε he)
  have eq : Ψ δ=Ψ ε := Prod.ext (pt_inj k.hp k.po k.mp F1 G1 e1) (pt_inj k.hp k.po k.mp F2 G2 e2)
  apply ne
  by_cases o : On m p Y δ.1 <;> by_cases o' : On m p Y ε.1
  · simp only [Ψ,if_pos o,if_pos o'] at eq
    obtain ⟨a,b⟩ := f2 _ (mem_active.mpr ⟨hd.1,o⟩) _ _ (mem_active.mpr ⟨he.1,o'⟩) _ eq
    refine Prod.ext a ?_
    have hd2 : δ.2=hop p (row m Y δ.1) ∨ δ.2=hop p (mate p (row m Y δ.1)) := by
      rcases hd.2 with h|h
      · exact h.2.2
      exact absurd o h.2.1
    have he2 : ε.2=hop p (row m Y ε.1) ∨ ε.2=hop p (mate p (row m Y ε.1)) := by
      rcases he.2 with h|h
      · exact h.2.2
      exact absurd o' h.2.1
    rw [←a] at he2 b
    by_cases g : δ.2=hop p (row m Y δ.1)
    · simp only [g,ne_eq,not_true,decide_false] at b
      have := b.symm
      simp only [decide_eq_false_iff_not,Classical.not_not] at this
      rw [g,this]
    have g' : ε.2≠hop p (row m Y δ.1) := by
      intro g'; simp [g,g'] at b
    rw [hd2.resolve_left g,he2.resolve_left g']
  · simp only [Ψ,if_pos o,if_neg o'] at eq
    exact absurd eq.symm ((g1 _ (hix.1 _ he o')).2 _ (mem_active.mpr ⟨hd.1,o⟩) _)
  · simp only [Ψ,if_neg o,if_pos o'] at eq
    exact absurd eq ((g1 _ (hix.1 _ hd o)).2 _ (mem_active.mpr ⟨he.1,o'⟩) _)
  simp only [Ψ,if_neg o,if_neg o'] at eq
  exact hix.2 _ _ hd o he o' (g2 _ (hix.1 _ hd o) _ (hix.1 _ he o') eq)

/-- the reserved edges at a cell of height four -/
theorem hub (k : Ctx m p) (pm : p≤m) (pY : Per Y (m*p)) (h4 : height m p Y=4)
    (p1 : CellPath m p Y y T) (e0 : W×W) : ∃ Φ : Nat×W → W×W,
      (∀ δ, dem m p Y δ → Occurs (Φ δ).1 (Φ δ).2 T ∧ Φ δ≠e0 ∧ ok m p C nxt Y δ (Φ δ).1 (Φ δ).2) ∧
      ∀ δ ε, dem m p Y δ → dem m p Y ε → δ≠ε → Φ δ≠Φ ε := by
  have pr : ∀ δ, dem m p Y δ → ¬On m p Y δ.1 ∧ Active p δ.2 ∧ hop p δ.2=row m Y δ.1 := by
    intro δ h; exact (h.2.resolve_left fun g => by have := g.1; omega).2
  obtain ⟨ix,hix⟩ := up_index k pY
  have len := cell_length k pY p1
  rw [h4] at len
  have bd : ups m p Y≤5 := by unfold ups; split <;> omega
  obtain ⟨ψ,g1,g2⟩ := greedy (X:=List.range (ups m p Y)) (Y:=pairs T) (used:=[e0]) (R:=fun _ _ => True)
    List.nodup_range (pairs_nodup p1.2.1) (by
      intro _ _; rw [all_count,pairs_length,List.length_range]; simp only [List.length_cons,List.length_nil]; omega)
  refine ⟨fun δ => ψ (ix δ),?_,?_⟩
  · intro δ hδ
    obtain ⟨off,aw,hw⟩ := pr δ hδ
    obtain ⟨o1,_,o2⟩ := g1 (ix δ) (List.mem_range.mpr (hix.1 _ hδ off))
    have o1 := mem_pairs.mp o1
    have c1 := (p1.2.2 _).mp (occurs_mem o1).1
    have c2 := (p1.2.2 _).mp (occurs_mem o1).2
    obtain ⟨s,sm,os,es⟩ := cell_edge k (cell_trans k.hp k.po (cell_symm k.hp k.po c1) c2) (trail_occ p1.1 o1)
    have os' := (cell_on k.hp k.po c1 sm).mpr os
    refine ⟨o1,by simpa using o2,c1,s,sm,fun e => off (e ▸ os'),os',es,?_,aw.1,?_⟩
    · rw [dem_cell c1 hδ off,←hw]; exact back (hop_edge k.hp aw)
    intro f
    have := put_height (p:=p) (w:=δ.2) (X:=(ψ (ix δ)).1) k.mp hδ.1
    rw [f,if_pos aw,←cell_height k.hp k.po c1,if_neg (by rw [←cell_on k.hp k.po c1 hδ.1]; exact off)] at this
    change 4+0=height m p Y+1 at this
    omega
  intro δ ε hδ hε ne e
  exact ne (hix.2 _ _ hδ (pr δ hδ).1 hε (pr ε hε).1 (g2 _ (List.mem_range.mpr (hix.1 _ hδ (pr δ hδ).1)) _
    (List.mem_range.mpr (hix.1 _ hε (pr ε hε).1)) e))
end Assemble
#print axioms Assemble.fill
#print axioms Assemble.hub

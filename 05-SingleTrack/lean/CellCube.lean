import CellRows
set_option linter.unusedVariables false
/-! The Boolean cube of a cell, coordinates indexed by the active rows. -/
namespace RowCell
open DD RowPair LocalCube
open scoped Classical
variable {m p n d q k r s i : Nat} {c x y u v w z z' : W} {L : List W}

def zero : W := fun _ => false
/-- The word of the cell of c with coordinate vector z. -/
noncomputable def pt (m p : Nat) (c z : W) : W := fun i =>
  if z (i%m)=true then mate p (row m c (i%m)) (i/m) else c i
noncomputable def coord (m : Nat) (c x : W) : W := fun r => decide (r<m ∧ row m x r≠row m c r)

theorem pt_row (mp : 0<m) (sm : s<m) (c z) :
    row m (pt m p c z) s = if z s=true then mate p (row m c s) else row m c s := by
  have a (j) : (s+m*j)%m=s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  have b (j) : (s+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  funext j
  by_cases h : z s=true
  · rw [if_pos h]
    simp only [row,pt,a,b,h,if_true]
  rw [if_neg h]
  simp only [row,pt,a,if_neg h]

theorem pt_cell (hp : Prime p) (po : p%2=1) (mp : 0<m) (pc : Per c (m*p)) (z) :
    SameCell m p c (pt m p c z) := by
  refine ⟨pc,?_,?_⟩
  · apply per_of_rows mp
    intro r rm
    rw [pt_row mp rm]
    split
    · exact mate_per hp po (row_per pc r)
    exact row_per pc r
  intro r rm
  rw [pt_row mp rm]
  split
  · exact .inr rfl
  exact .inl rfl

theorem pt_coord (mp : 0<m) (h : SameCell m p c x) : pt m p c (coord m c x)=x := by
  apply word_ext mp
  intro r rm
  rw [pt_row mp rm]
  by_cases e : row m x r=row m c r
  · rw [if_neg (by simp [coord,e]),e]
  rw [if_pos (by simp [coord,e,rm])]
  exact ((h.2.2 r rm).resolve_left e).symm

theorem coord_face (h : SameCell m p c x) : Face (activeRows m p c) zero (coord m c x) := by
  intro r hr
  change decide _=false
  apply decide_eq_false
  rintro ⟨rm,ne⟩
  apply ne
  have a : ¬Active p (row m c r) := fun a => hr (mem_active.mpr ⟨rm,a⟩)
  rcases h.2.2 r rm with e|e
  · exact e
  rw [e,mate_const a]

theorem pt_zero (c) : pt m p c zero=c := by
  funext i; simp [pt,zero]

theorem mate_ne (hp : Prime p) (po : p%2=1) (a : Active p x) : mate p x≠x := by
  intro e
  have h := mate_parity hp po a
  rw [e] at h
  exact h rfl

theorem pt_inj (hp : Prime p) (po : p%2=1) (mp : 0<m)
    (f : Face (activeRows m p c) zero z) (g : Face (activeRows m p c) zero z')
    (e : pt m p c z=pt m p c z') : z=z' := by
  funext r
  by_cases h : r∈activeRows m p c
  · obtain ⟨rm,a⟩ := mem_active.mp h
    have t := congrArg (fun w => row m w r) e
    simp only [pt_row mp rm] at t
    have n := mate_ne hp po a
    cases u : z r <;> cases v : z' r <;> simp [u,v] at t ⊢
    · exact n t.symm
    exact n t
  rw [f r h,g r h]

theorem pt_edge (hp : Prime p) (po : p%2=1) (mp : 0<m) (pc : Per c (m*p))
    (f : Face (activeRows m p c) zero z) (g : Face (activeRows m p c) zero z')
    (e : Edge z z' m) : Edge (pt m p c z) (pt m p c z') (m*p) := by
  obtain ⟨r,rm,ne,eq⟩ := e
  have h : r∈activeRows m p c := Classical.byContradiction fun h => ne ((f r h).trans (g r h).symm)
  have a := (mem_active.mp h).2
  have l := edge hp (mate_link hp po a)
  apply edge_of_row mp (pt_cell hp po mp pc z).2.1 (pt_cell hp po mp pc z').2.1 rm
  · rw [pt_row mp rm,pt_row mp rm]
    cases u : z r <;> cases v : z' r <;> simp [u,v] at ne ⊢
    · exact l
    exact back l
  intro s sm sn
  rw [pt_row mp sm,pt_row mp sm,eq s sm sn]

theorem pt_change (mp : 0<m) (rm : r<m) (hp : Prime p) (po : p%2=1) (c z) :
    pt m p c (change r z)=turn m p r (pt m p c z) := by
  apply word_ext mp
  intro s sm
  rw [pt_row mp sm,turn_row mp rm sm,pt_row mp rm,pt_row mp sm]
  by_cases h : s=r
  · subst s
    cases u : z r <;> simp [change,u,mate_mate hp po]
  simp [change,h]

def cut (z : W) (k : Nat) : W := fun r => decide (r<k) && z r

theorem pt_parity (hp : Prime p) (po : p%2=1) (mp : 0<m) (pc : Per c (m*p))
    (f : Face (activeRows m p c) zero z) :
    P (pt m p c z) (m*p)=(P c (m*p) ^^ P z m) := by
  have aux : ∀ k, k≤m → P (pt m p c (cut z k)) (m*p)=(P c (m*p) ^^ P z k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : cut z 0=zero := by funext i; simp [cut,zero]
      rw [e,pt_zero,P,Bool.xor_false]
    | succ k ih =>
      intro km
      have h := ih (by omega)
      rw [P]
      cases b : z k with
      | false =>
        have e : cut z (k+1)=cut z k := by
          funext i
          by_cases t : i=k
          · subst i; simp [cut,b]
          simp [cut,show i<k+1 ↔ i<k by omega]
        rw [e,h,Bool.xor_false]
      | true =>
        have e : cut z (k+1)=change k (cut z k) := by
          funext i
          by_cases t : i=k
          · subst i; simp [cut,b,change]
          simp [cut,change,t,show i<k+1 ↔ i<k by omega]
        have a : On m p c k := by
          have l : k∈activeRows m p c := Classical.byContradiction fun l => by
            have := f k l
            rw [b] at this;exact absurd this (by simp [zero])
          exact (mem_active.mp l).2
        have cc := pt_cell hp po mp pc (cut z k)
        have g := flip_parity (turn_edge hp po mp (by omega : k<m) cc.2.1
          ((cell_on hp po cc (by omega)).mp a))
        rw [e,pt_change mp (by omega) hp po]
        rw [h] at g
        revert g
        generalize P (turn m p k (pt m p c (cut z k))) (m*p)=A
        cases P c (m*p) <;> cases P z k <;> cases A <;> decide
  have h := aux m (Nat.le_refl _)
  have e : pt m p c (cut z m)=pt m p c z := by
    apply word_ext mp
    intro r rm
    rw [pt_row mp rm,pt_row mp rm]
    simp [cut,rm]
  rwa [e] at h

theorem pt_trail (hp : Prime p) (po : p%2=1) (mp : 0<m) (pc : Per c (m*p))
    (t : Trail m z L z') (f : ∀ w∈L, Face (activeRows m p c) zero w) :
    Trail (m*p) (pt m p c z) (L.map (pt m p c)) (pt m p c z') := by
  induction t with
  | single => exact .single _
  | step e t ih =>
    have g := fun w hw => f w (List.mem_cons_of_mem _ hw)
    exact .step (pt_edge hp po mp pc (f _ (by simp)) (g _ (head t)) e) (ih g)

theorem segment_cell (hp : Prime p) (po : p%2=1) (mp : 0<m) (pc : Per c (m*p))
    (f : Face (activeRows m p c) zero z) (t : Segment m (activeRows m p c) z z' L) :
    CellPath m p (pt m p c z) (pt m p c z') (L.map (pt m p c)) := by
  have g : ∀ w∈L, Face (activeRows m p c) zero w := fun w hw => combine f ((t.2.2 w).mp hw)
  refine ⟨pt_trail hp po mp pc t.1 g,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact t.2.1.imp_of_mem fun a b ne e => ne (pt_inj hp po mp (g _ a) (g _ b) e)
  intro w
  rw [List.mem_map]
  have cz := pt_cell hp po mp pc z
  constructor
  · rintro ⟨v,_,rfl⟩
    exact cell_trans hp po (cell_symm hp po cz) (pt_cell hp po mp pc v)
  intro h
  have b := cell_trans hp po cz h
  exact ⟨coord m c w,(t.2.2 _).mpr (combine (same f) (coord_face b)),pt_coord mp b⟩

theorem active_nodup : (activeRows m p x).Nodup := List.filter_sublist.nodup List.nodup_range

theorem zero_parity (k) : P zero k=false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [P,ih];rfl

theorem cell_path (hp : Prime p) (po : p%2=1) (mp : 0<m) (h : SameCell m p x y)
    (par : P x (m*p)≠P y (m*p)) : ∃ T, CellPath m p x y T := by
  have f := coord_face h
  have e := pt_parity hp po mp h.1 f
  rw [pt_coord mp h] at e
  obtain ⟨T,t⟩ := lace (n:=m) (activeRows m p x) zero (coord m x y) active_nodup
    (fun i hi => (mem_active.mp hi).1) f (by
      rw [zero_parity]
      intro g
      rw [←g,Bool.xor_false] at e
      exact par e.symm)
  have g := segment_cell hp po mp h.1 (fun _ _ => rfl) t
  rw [pt_zero,pt_coord mp h] at g
  exact ⟨_,g⟩

theorem across_map (f : W → W) (h : Across u v L) : Across (f u) (f v) (L.map f) := by
  rcases h with ⟨A,B,rfl⟩|⟨A,B,rfl⟩
  · exact .inl ⟨A.map f,B.map f,by simp⟩
  exact .inr ⟨A.map f,B.map f,by simp⟩

theorem onCycle_map (f : W → W) (h : onCycle u v x y L) :
    onCycle (f u) (f v) (f x) (f y) (L.map f) := by
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (across_map f h)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨rfl,rfl⟩)

theorem tail (t : Trail n x L y) : y∈L := by
  induction t with
  | single => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem cell_cycle (hp : Prime p) (po : p%2=1) (mp : 0<m) (h2 : 2≤height m p x)
    (h : SameCell m p x w) (rm : r<m) (sm : s<m) (hr : On m p x r) (hs : On m p x s) :
    ∃ y T, CellPath m p x y T ∧ Edge y x (m*p) ∧
      onCycle w (turn m p r w) x y T ∧ onCycle x (turn m p s x) x y T := by
  obtain ⟨y,B,b,c,e,f⟩ := two_edges (n:=m) (x:=zero) (z:=coord m x w) (active_nodup (m:=m) (p:=p) (x:=x))
    (fun i hi => (mem_active.mp hi).1) h2 (mem_active.mpr ⟨rm,hr⟩) (mem_active.mpr ⟨sm,hs⟩)
    (coord_face h)
  have z0 : Face (activeRows m p x) zero zero := fun _ _ => rfl
  have g := segment_cell hp po mp h.1 z0 b
  have yf : Face (activeRows m p x) zero y := by
    exact (b.2.2 y).mp (tail b.1)
  have c' := pt_edge hp po mp h.1 yf z0 c
  have e' := onCycle_map (pt m p x) e
  have f' := onCycle_map (pt m p x) f
  rw [pt_change mp rm hp po,pt_coord mp h,pt_zero] at e'
  rw [pt_change mp sm hp po,pt_zero] at f'
  rw [pt_zero] at g c'
  exact ⟨_,_,g,c',e',f'⟩
end RowCell

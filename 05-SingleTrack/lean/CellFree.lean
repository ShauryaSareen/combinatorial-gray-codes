import CellCube
set_option linter.unusedVariables false
/-! Freeness at prime-power length and the stock of cells. -/
namespace RowCell
open DD RowPair LocalCube
open scoped Classical
variable {m p n d q k r s i j : Nat} {c x y u v w z z' : W} {L T C : List W}

theorem pow_pos' (hp : Prime p) (k) : 0<p^k := Nat.pow_pos (by have := hp.1;omega)

/-- Any repeated rotation forces the m-step rotation. -/
theorem fixed_step (hp : Prime p) (px : Per x (p^k*p)) (il : i<p^k*p) (ip : 0<i)
    (e : R x i=x) : R x (p^k)=x := by
  have n0 : 0<p^k*p := by omega
  obtain ⟨b,h⟩ := px.root n0
  have bi := h.dvd e
  obtain ⟨t,ht⟩ := h.dvd px
  have bl : b<p^k*p := Nat.lt_of_le_of_lt (Nat.le_of_dvd ip bi) il
  obtain ⟨a,ha⟩ := Gray06E.proper_factor hp ht.symm bl
  have hb : Per x b := h.2.1
  have g := hb.red (p^k)
  rw [ha,Nat.mul_mod_right,r0] at g
  rw [ha];exact g.symm

theorem step_constant (h : R x m=x) (r) : Constant (row m x r) := by
  have a : ∀ j, x (r+m*j)=x r := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show r+(m*j+m)=m+(r+m*j) by omega]
      exact (congrFun h _).trans ih
  intro j
  exact (a j).trans (a 0).symm

theorem full_iff (hp : Prime p) (px : Per x (p^k*p)) :
    Full (p^k*p) x ↔ 0<height (p^k) p x := by
  have mp := pow_pos' hp k
  have p1 := hp.1
  rw [height_pos]
  constructor
  · intro f
    apply Classical.byContradiction
    intro none
    have e : R x (p^k)=x := by
      apply word_ext mp
      intro r rm
      rw [row_rot,Nat.add_comm]
      have g := row_shift (m:=p^k) x r 1
      rw [Nat.mul_one] at g
      rw [g]
      have c : Constant (row (p^k) x r) := Classical.byContradiction fun c =>
        none ⟨r,rm,row_per px r,c⟩
      funext j
      exact (c _).trans (c j).symm
    have := f.2 (p^k) (by
      calc p^k=p^k*1 := (Nat.mul_one _).symm
        _ < p^k*p := Nat.mul_lt_mul_of_pos_left p1 mp) e
    omega
  rintro ⟨r,rm,a⟩
  refine ⟨px,fun i il e => ?_⟩
  apply Classical.byContradiction
  intro ne
  exact a.2 (step_constant (fixed_step hp px il (by omega) e) r)

theorem cell_free (hp : Prime p) (po : p%2=1) (h : 0<height (p^k) p x) (il : i<p^k*p)
    (c : SameCell (p^k) p x (R x i)) : i=0 := by
  have mp := pow_pos' hp k
  have b := cell_base hp po mp c.1
  have e := (cell_iff hp po mp c.1 c.2.1).mp c
  rw [base_rot hp po mp c.1] at e
  rw [cell_height hp po b] at h
  exact ((full_iff hp b.2.1).mpr h).2 i il e.symm

theorem cell_inj (hp : Prime p) (po : p%2=1) (h : 0<height (p^k) p x)
    (c : SameCell (p^k) p x (R x i)) : R x i=x := by
  have pp := hp.1
  have n0 : 0<p^k*p := Nat.mul_pos (pow_pos' hp k) (by omega)
  have px := c.1
  rw [←px.red i] at c ⊢
  rw [cell_free hp po h (Nat.mod_lt _ n0) c,r0]

/-- All periodic words, as a finite list. -/
def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).flatMap (fun l => [false::l,true::l])
theorem mem_bits (l : List Bool) : l∈bitWords l.length := by
  induction l with
  | nil => simp [bitWords]
  | cons b l ih =>
    rw [List.length_cons,bitWords,List.mem_flatMap]
    exact ⟨l,ih,by cases b <;> simp⟩
def stretch (n : Nat) (l : List Bool) : W := fun i => l.getD (i%n) false
theorem finite_words (n0 : 0<n) : ∃ L : List W, ∀ x, Per x n → x∈L := by
  refine ⟨(bitWords n).map (stretch n),fun x px => ?_⟩
  rw [List.mem_map]
  refine ⟨(List.range n).map x,?_,?_⟩
  · have := mem_bits ((List.range n).map x)
    rwa [List.length_map,List.length_range] at this
  funext i
  have l := Nat.mod_lt i n0
  simp [stretch,List.getD_eq_getElem?_getD,l,px.bit]

/-- Greedy choice of one element per class. -/
theorem transversal (E : W → W → Prop) (refl : ∀ x, E x x) (L : List W) :
    ∃ C : List W, (∀ c∈C, c∈L) ∧ C.Pairwise (fun c d => ¬E c d) ∧ ∀ w∈L, ∃ c∈C, E c w ∨ E w c := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x L ih =>
    obtain ⟨C,a,b,c⟩ := ih
    by_cases h : ∃ d∈C, E x d
    · refine ⟨C,fun d hd => List.mem_cons_of_mem _ (a d hd),b,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · obtain ⟨d,hd,e⟩ := h
        exact ⟨d,hd,.inr e⟩
      exact c w hw
    refine ⟨x::C,?_,List.pairwise_cons.mpr ⟨fun d hd e => h ⟨d,hd,e⟩,b⟩,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · simp
      exact List.mem_cons_of_mem _ (a d hd)
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨w,by simp,.inl (refl w)⟩
    obtain ⟨d,hd,e⟩ := c w hw
    exact ⟨d,List.mem_cons_of_mem _ hd,e⟩

theorem undo_rot (n0 : 0<n) (px : Per x n) (i) : ∃ j, R (R x i) j=x := by
  have l := Nat.mod_lt i n0
  refine ⟨n-i%n,?_⟩
  rw [←px.red i,rr,Nat.add_sub_of_le (by omega)]
  exact px

theorem rot_cell_symm (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p))
    (h : SameCell m p (R x i) y) : ∃ j, SameCell m p (R y j) x := by
  have pp := hp.1
  obtain ⟨j,e⟩ := undo_rot (Nat.mul_pos mp (by omega : 0<p)) px i
  have g := cell_rot hp po mp (cell_symm hp po h) j
  rw [e] at g
  exact ⟨j,g⟩

theorem cell_system (hp : Prime p) (po : p%2=1) (k) : ∃ C, CellSystem (p^k) p C := by
  have mp := pow_pos' hp k
  have pp := hp.1
  have n0 : 0<p^k*p := Nat.mul_pos mp (by omega)
  obtain ⟨L,hL⟩ := finite_words n0
  let good := fun c => Per c (p^k*p) ∧ 0<height (p^k) p c
  obtain ⟨C,a,b,c⟩ := transversal (fun c d => c=d ∨ ∃ i, SameCell (p^k) p (R c i) d)
    (fun _ => .inl rfl) (L.filter (fun c => decide (good c)))
  have g : ∀ c∈C, good c := fun c hc => by simpa using (List.mem_filter.mp (a c hc)).2
  refine ⟨C,g,b.imp (fun h i e => h (.inr ⟨i,e⟩)),?_⟩
  intro w pw hw
  obtain ⟨d,hd,e⟩ := c w (List.mem_filter.mpr ⟨hL w pw,by simp [good,pw,hw]⟩)
  refine ⟨d,hd,?_⟩
  have self : ∃ i, SameCell (p^k) p (R w i) w := ⟨0,by rw [r0];exact cell_refl pw⟩
  rcases e with (rfl|e)|(rfl|⟨i,e⟩)
  · exact self
  · exact e
  · exact self
  exact rot_cell_symm hp po mp pw e

theorem stream_of_cells (hp : Prime p) (po : p%2=1) (sys : CellSystem (p^k) p C) {T : List W}
    (t : Trail (p^k*p) x T y) (close : Edge y (R x d) (p^k*p)) (nd : T.Nodup)
    (mem : ∀ w, w∈T ↔ ∃ c∈C, SameCell (p^k) p c w) : StreamTour (p^k*p) d := by
  have mp := pow_pos' hp k
  obtain ⟨g,sep,cov⟩ := sys
  have hh {c w} (hc : c∈C) (s : SameCell (p^k) p c w) : 0<height (p^k) p w := by
    rw [←cell_height hp po s];exact (g c hc).2
  have pair : ∀ c∈C, ∀ d∈C, ∀ i, SameCell (p^k) p (R c i) d → c=d := by
    have q : C.Pairwise (fun c d => (∀ i, ¬SameCell (p^k) p (R c i) d) ∧
        ∀ i, ¬SameCell (p^k) p (R d i) c) := by
      apply sep.imp_of_mem
      intro a b ha hb h
      refine ⟨h,fun i e => ?_⟩
      obtain ⟨j,f⟩ := rot_cell_symm hp po mp (g b hb).1 e
      exact h j f
    clear sep cov mem
    induction q with
    | nil => simp
    | @cons a C h _ ih =>
      intro c hc d hd i e
      rcases List.mem_cons.mp hc with ec|hc' <;> rcases List.mem_cons.mp hd with ed|hd'
      · exact ec.trans ed.symm
      · rw [ec] at e;exact False.elim ((h d hd').1 i e)
      · rw [ed] at e;exact False.elim ((h c hc').2 i e)
      exact ih (fun c hc => g c (List.mem_cons_of_mem _ hc))
        (fun hc => hh (List.mem_cons_of_mem _ hc)) c hc' d hd' i e
  refine ⟨x,y,T,t,close,?_,nd,?_,?_⟩
  · intro w hw
    obtain ⟨c,hc,s⟩ := (mem w).mp hw
    exact (full_iff hp s.2.1).mpr (hh hc s)
  · intro v hv w hw i e
    obtain ⟨c,hc,s⟩ := (mem v).mp hv
    obtain ⟨d,hd,t⟩ := (mem w).mp hw
    have a := cell_rot hp po mp s i
    rw [e] at a
    have b := pair c hc d hd i (cell_trans hp po a (cell_symm hp po t))
    subst d
    have f := cell_trans hp po (cell_symm hp po s) t
    rw [←e] at f
    exact (cell_inj hp po (hh hc s) f).symm.trans e
  intro w fw
  obtain ⟨c,hc,i,s⟩ := cov w fw.1 ((full_iff hp fw.1).mp fw)
  obtain ⟨j,e⟩ := rot_cell_symm hp po mp (g c hc).1 s
  have pp := hp.1
  obtain ⟨l,b⟩ := undo_rot (Nat.mul_pos mp (by omega : 0<p)) fw.1 j
  exact ⟨R w j,(mem _).mpr ⟨c,hc,cell_symm hp po e⟩,l,b⟩

-- the unit-offset root
theorem lt_grid (rm : r<m) (jp : j<p) : r+m*j<m*p :=
  calc r+m*j < m+m*j := by omega
    _ = m*(j+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
    _ ≤ m*p := Nat.mul_le_mul_left _ jp

theorem root_per : Per (rootWord m p) (m*p) := by
  funext j
  simp [R,rootWord,Nat.add_mod_left]

theorem root_row (hp : Prime p) (mp : 0<m) (rm : r<m) : row m (rootWord m p) r=single p := by
  have p1 := hp.1
  have pp : 0<p := by omega
  have ps : Per (single p) p := by funext j;simp [R,single,Nat.add_mod_left]
  have h : EqP (row m (rootWord m p) r) (single p) p := by
    intro j jp
    simp only [row,rootWord,single,Nat.mod_eq_of_lt (lt_grid rm jp),Nat.mod_eq_of_lt jp]
    apply decide_eq_decide.mpr
    have e : m*p=m*(p-1)+m := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [e,Nat.add_sub_cancel]
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      have l : m*(j+1)≤m*(p-1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at l
      omega
    rintro rfl
    omega
  exact h.all (row_per root_per r) ps pp

theorem mate_single (hp : Prime p) (po : p%2=1) : mate p (single p)=doublet p := by
  have h := normalized hp po 0
  rw [r0,r0] at h
  exact mate_eq hp po h

theorem root_on (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) : On m p (rootWord m p) r := by
  have h := normalized hp po 0
  rw [r0] at h
  unfold On
  rw [root_row hp mp rm]
  exact h.1

theorem root_contact (hp : Prime p) (po : p%2=1) (mp : 0<m) :
    Edge (turn m p (m-1) (rootWord m p)) (R (rootWord m p) 1) (m*p) := by
  have p1 := hp.1
  have p2 : 2<p := by omega
  have rm : m-1<m := by omega
  apply edge_of_row mp (turn_per hp po mp root_per _) (root_per.rot 1) rm
  · rw [turn_row mp rm rm,if_pos rfl,root_row hp mp rm,mate_single hp po,row_rot]
    have e := row_shift (m:=m) (rootWord m p) 0 1
    rw [Nat.zero_add,Nat.mul_one] at e
    rw [show 1+(m-1)=m by omega,e,root_row hp mp mp]
    refine ⟨p-1,by omega,?_,?_⟩
    · simp [doublet,R,single,Nat.mod_eq_of_lt (by omega : p-1<p),show p-2≤p-1 by omega,
        show 1+(p-1)=p by omega];omega
    intro j jp ne
    simp only [doublet,R,single,Nat.mod_eq_of_lt jp,Nat.mod_eq_of_lt (by omega : 1+j<p)]
    apply decide_eq_decide.mpr
    omega
  intro s sm ne
  rw [turn_row mp rm sm,if_neg ne,row_rot,root_row hp mp sm,root_row hp mp (by omega)]
end RowCell

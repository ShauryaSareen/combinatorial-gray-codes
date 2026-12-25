import CellHop
import Allocation
set_option linter.unusedVariables false
/-! Capacity-one upward assignment between consecutive heights, along hops. -/
namespace RowCell
open DD RowPair LocalCube
open scoped Classical
variable {m p n d q k r s i j t : Nat} {a b c x y u v w z : W} {C : List W}

/-- replace row r (r < m) by v -/
noncomputable def put (m r : Nat) (v x : W) : W := fun j => if j%m=r then v (j/m) else x j

theorem put_row (mp : 0<m) (rm : r<m) (sm : s<m) :
    row m (put m r v x) s = if s=r then v else row m x s := by
  have a (j) : (s+m*j)%m=s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  have b (j) : (s+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  funext j
  by_cases h : s=r
  · subst s;rw [if_pos rfl];simp only [row,put,a,b,if_true]
  rw [if_neg h];simp only [row,put,a,h,if_false]

theorem put_per (mp : 0<m) (rm : r<m) (pv : Per v p) (px : Per x (m*p)) :
    Per (put m r v x) (m*p) := by
  apply per_of_rows mp
  intro s sm
  rw [put_row mp rm sm]
  split
  · exact pv
  exact row_per px s

/-- all rows of a replaced word -/
theorem put_row' (mp : 0<m) (rm : r<m) (s) :
    row m (put m r v x) s = if s%m=r then R v (s/m) else row m x s := by
  rw [row_red (put m r v x) s,put_row mp rm (Nat.mod_lt _ mp)]
  by_cases h : s%m=r
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h,←row_red]

theorem row_rigid (hp : Prime p) (ax : Active p x) (e : R x i=R x j) : i%p=j%p := by
  have pp : 0<p := by have := hp.1;omega
  obtain ⟨b,_,s⟩ := leastRot (ax.1.rot i) pp
  have s' := s
  rw [e,rr] at s'
  rw [rr] at s
  have h := unique_min hp ax s s'
  rw [Nat.add_comm i,Nat.add_comm j] at h
  exact (cancel_mod pp b i j).mp h

theorem system_unique (hp : Prime p) (po : p%2=1) (mp : 0<m) (sys : CellSystem m p C)
    (hc : c∈C) (hd : d'∈C) (h : SameCell m p (R c i) d') : c=d' := by
  have g := sys.1
  have sep := sys.2.1
  have q : C.Pairwise (fun c d => (∀ i, ¬SameCell m p (R c i) d) ∧ ∀ i, ¬SameCell m p (R d i) c) := by
    apply sep.imp_of_mem
    intro a b ha hb h
    refine ⟨h,fun i e => ?_⟩
    obtain ⟨j,f⟩ := rot_cell_symm hp po mp (g b hb).1 e
    exact h j f
  clear sep g sys
  induction q with
  | nil => simp at hc
  | @cons a C h1 _ ih =>
    rcases List.mem_cons.mp hc with ec|hc' <;> rcases List.mem_cons.mp hd with ed|hd'
    · exact ec.trans ed.symm
    · rw [ec] at h;exact False.elim ((h1 _ hd').1 i h)
    · rw [ed] at h;exact False.elim ((h1 _ hc').2 i h)
    exact ih hc' hd'

theorem system_nodup (sys : CellSystem m p C) : C.Nodup := by
  apply sys.2.1.imp_of_mem
  intro a b ha hb h e
  subst e
  exact h 0 (by rw [r0];exact cell_refl (sys.1 a ha).1)

theorem filter_add {f g : Nat → Bool} (L : List Nat) (nd : L.Nodup) (hr : r∈L) (f0 : f r=false)
    (g1 : g r=true) (same : ∀ s∈L, s≠r → g s=f s) : (L.filter g).length=(L.filter f).length+1 := by
  induction L with
  | nil => simp at hr
  | cons a L ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    by_cases h : a=r
    · subst a
      have e : L.filter g=L.filter f := List.filter_congr (fun s hs => same s (List.mem_cons_of_mem _ hs)
        (fun e => na (e ▸ hs)))
      simp [f0,g1,e]
    have hr' : r∈L := (List.mem_cons.mp hr).resolve_left (Ne.symm h)
    have i := ih nl hr' (fun s hs => same s (List.mem_cons_of_mem _ hs))
    have e := same a (by simp) h
    cases c : f a <;> simp [c,e,i]

theorem filter_compl (f : Nat → Bool) (L : List Nat) :
    (L.filter f).length+(L.filter (fun x => !f x)).length=L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [h] <;> omega

theorem put_height (hp : Prime p) (mp : 0<m) (rm : r<m) (av : Active p v) (off : ¬On m p x r) :
    height m p (put m r v x)=height m p x+1 := by
  apply filter_add _ List.nodup_range (List.mem_range.mpr rm) (r:=r)
  · simp [off]
  · apply decide_eq_true
    unfold On
    rw [put_row mp rm rm,if_pos rfl];exact av
  intro s hs ne
  apply decide_eq_decide.mpr
  unfold On
  rw [put_row mp rm (List.mem_range.mp hs),if_neg ne]

noncomputable def quietRows (m p : Nat) (x : W) : List Nat :=
  (List.range m).filter (fun r => !decide (On m p x r))
theorem quiet_count : height m p x+(quietRows m p x).length=m := by
  have := filter_compl (fun r => decide (On m p x r)) (List.range m)
  rwa [List.length_range] at this
theorem mem_quiet : r∈quietRows m p x ↔ r<m ∧ ¬On m p x r := by simp [quietRows]

/-- base word of the free class hopping to c -/
noncomputable def lift (p : Nat) (c : W) : W :=
  if h : ∃ w, Active p w ∧ hop p w=c then Classical.choose h else c
theorem lift_spec (hp : Prime p) (po : p%2=1) (pc : Per c p) (na : ¬Active p c) :
    Active p (lift p c) ∧ ∀ i, Active p (R (lift p c) i) ∧ hop p (R (lift p c) i)=c := by
  have pp : 0<p := by have := hp.1;omega
  have cc : Constant c := Classical.byContradiction fun h => na ⟨pc,h⟩
  obtain ⟨w,h1,h2,_⟩ := hop_fibre hp po pc cc
  have ex : ∃ w, Active p w ∧ hop p w=c := ⟨w,h1,h2⟩
  have s := Classical.choose_spec ex
  have e : lift p c=Classical.choose ex := by rw [lift,dif_pos ex]
  rw [←e] at s
  refine ⟨s.1,fun i => ⟨active_rot pp s.1 i,?_⟩⟩
  rw [hop_rot hp s.1.1,s.2,const_rot (const_cases cc)]

/-- The word above d obtained by activating the constant row r, with rotation i. -/
noncomputable def above (m p : Nat) (e : W × Nat × Nat) : W :=
  put m e.2.1 (R (lift p (row m e.1 e.2.1)) e.2.2) e.1

theorem above_spec (hp : Prime p) (po : p%2=1) (mp : 0<m) {x : W} (px : Per x (m*p))
    (rm : r<m) (off : ¬On m p x r) (i) :
    Per (above m p (x,r,i)) (m*p) ∧ height m p (above m p (x,r,i))=height m p x+1 ∧
    On m p (above m p (x,r,i)) r ∧ jump m p r (above m p (x,r,i))=x := by
  have l := (lift_spec hp po (row_per px r) off).2 i
  refine ⟨put_per mp rm l.1.1 px,put_height hp mp rm l.1 off,?_,?_⟩
  · unfold On above
    rw [put_row mp rm rm,if_pos rfl];exact l.1
  apply word_ext mp
  intro s sm
  unfold above
  rw [jump_row mp rm sm]
  by_cases h : s=r
  · rw [if_pos h,put_row mp rm rm,if_pos rfl,h];exact l.2
  rw [if_neg h,put_row mp rm sm,if_neg h]

/-- An upper cell sees each lower incidence through a row and an endpoint, once. -/
theorem above_inj (hp : Prime p) (po : p%2=1) (sys : CellSystem (p^k) p C)
    (py : Per y (p^k*p)) {x x' : W} {r r' i i' j j' : Nat}
    (hx : x∈C) (hx' : x'∈C) (rm : r<p^k) (rm' : r'<p^k)
    (off : ¬On (p^k) p x r) (off' : ¬On (p^k) p x' r') (il : i<p) (il' : i'<p)
    (g : SameCell (p^k) p (R y j) (above (p^k) p (x,r,i)))
    (g' : SameCell (p^k) p (R y j') (above (p^k) p (x',r',i')))
    (rows : (r+j)%p^k=(r'+j')%p^k)
    (par : P (row (p^k) (above (p^k) p (x,r,i)) r) p=P (row (p^k) (above (p^k) p (x',r',i')) r') p) :
    x=x' ∧ r=r' ∧ i=i' := by
  have mp := pow_pos' hp k
  have pp : 0<p := by have := hp.1;omega
  have n0 : 0<p^k*p := Nat.mul_pos mp pp
  let s := (r+j)%p^k
  have sm : s<p^k := Nat.mod_lt _ mp
  let e0 := P (row (p^k) (above (p^k) p (x,r,i)) r) p
  let α : W := if P (row (p^k) y s) p=e0 then row (p^k) y s else mate p (row (p^k) y s)
  have pα : Per α p := by
    simp only [α];split
    · exact row_per py s
    exact mate_per hp po (row_per py s)
  -- the touched row, read in y
  have key : ∀ {x r i j}, x∈C → r<p^k → ¬On (p^k) p x r →
      SameCell (p^k) p (R y j) (above (p^k) p (x,r,i)) → (r+j)%p^k=s →
      P (row (p^k) (above (p^k) p (x,r,i)) r) p=e0 →
      row (p^k) (above (p^k) p (x,r,i)) r=R α ((r+j)/p^k) ∧
      SameCell (p^k) p (R (put (p^k) s (hop p α) y) j) x := by
    intro x r i j hx rm off g es ep
    have px := (sys.1 x hx).1
    obtain ⟨pa,_,on,down⟩ := above_spec hp po mp px rm off i
    have t : row (p^k) (above (p^k) p (x,r,i)) r=R α ((r+j)/p^k) := by
      have h := g.2.2 r rm
      have ry : row (p^k) (R y j) r=R (row (p^k) y s) ((r+j)/p^k) := by
        rw [row_rot,Nat.add_comm j r,row_red y (r+j),es]
      rw [ry,mate_rot hp po (row_per py s)] at h
      have act : Active p (row (p^k) y s) := by
        have o := (cell_on hp po g rm).mpr on
        unfold On at o
        rw [ry] at o
        exact (rot_active pp (row_per py s) _).mp o
      have mpar := mate_parity hp po act
      simp only [α]
      rcases h with h|h
      · have : P (row (p^k) y s) p=e0 := by rw [←ep,h,(row_per py s).par]
        rw [if_pos this];exact h
      have q : P (mate p (row (p^k) y s)) p=e0 := by
        rw [←ep,h,(mate_per hp po (row_per py s)).par]
      rw [if_neg (fun e => mpar (e.trans q.symm))];exact h
    refine ⟨t,(put_per mp sm (hop_per hp pα) py).rot j,px,?_⟩
    intro q qm
    rw [row_rot,put_row' mp sm]
    by_cases h : q=r
    · subst q
      rw [Nat.add_comm j r,if_pos es]
      left
      have d := congrArg (fun w => row (p^k) w r) down
      simp only [jump_row mp rm rm,if_true] at d
      rw [←d,t,hop_rot hp pα]
    have ne : (j+q)%p^k≠s := by
      intro e
      rw [←es,Nat.add_comm r j,cancel_mod mp,Nat.mod_eq_of_lt qm,Nat.mod_eq_of_lt rm] at e
      exact h e
    rw [if_neg ne,←row_rot]
    have d : row (p^k) (above (p^k) p (x,r,i)) q=row (p^k) x q := by
      unfold above
      rw [put_row mp rm qm,if_neg h]
    rw [←d]
    exact g.2.2 q qm
  obtain ⟨t1,c1⟩ := key hx rm off g rfl rfl
  obtain ⟨t2,c2⟩ := key hx' rm' off' g' rows.symm par.symm
  let D := put (p^k) s (hop p α) y
  have pD : Per D (p^k*p) := put_per mp sm (hop_per hp pα) py
  have xx : x=x' := by
    obtain ⟨l,h⟩ := rot_cell_symm hp po mp pD c1
    have h1 := cell_rot hp po mp (cell_symm hp po h) j'
    have h2 := cell_trans hp po (cell_symm hp po h1) c2
    rw [rr] at h2
    exact system_unique hp po mp sys hx hx' h2
  subst x'
  have hh : 0<height (p^k) p (R D j) := by
    rw [cell_height hp po c1];exact (sys.1 x hx).2
  have jj : j%(p^k*p)=j'%(p^k*p) := by
    have c3 := cell_trans hp po c1 (cell_symm hp po c2)
    obtain ⟨l,e⟩ := undo_rot n0 pD j
    have e2 : R (R D j) (l+j')=R D j' := by rw [←rr,e]
    change SameCell (p^k) p (R D j) (R D j') at c3
    rw [←e2] at c3
    have e3 := cell_inj hp po hh c3
    rw [e2] at e3
    have full : Full (p^k*p) D := (full_iff hp pD).mpr (by rw [←height_rot hp mp pD j];exact hh)
    -- compare the two rotations of a full word
    obtain ⟨l2,e4⟩ := undo_rot n0 pD j
    have a1 : R D (j+l2)=D := by rw [←rr];exact e4
    have a2 : R D (j'+l2)=D := by rw [←rr,e3];exact e4
    rw [←pD.red] at a1 a2
    have z1 := full.2 _ (Nat.mod_lt _ n0) a1
    have z2 := full.2 _ (Nat.mod_lt _ n0) a2
    rw [Nat.add_comm] at z1 z2
    exact (cancel_mod n0 l2 j j').mp (z1.trans z2.symm)
  have jm : j%p^k=j'%p^k := by
    have h := congrArg (·%p^k) jj
    simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (p^k) p)] using h
  have rr' : r=r' := by
    have h : (j+r)%p^k=(j+r')%p^k := by
      rw [Nat.add_comm j r,rows,←Nat.add_mod_mod,←jm,Nat.add_mod_mod,Nat.add_comm]
    have := (cancel_mod mp j r r').mp h
    rwa [Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt rm'] at this
  subst r'
  refine ⟨rfl,rfl,?_⟩
  let Y := put (p^k) s α y
  have pY : Per Y (p^k*p) := put_per mp sm pα py
  have back {j} (h : (r+j)%p^k=s) : R α ((r+j)/p^k)=row (p^k) (R Y j) r := by
    rw [row_rot,Nat.add_comm j r]
    simp only [Y]
    rw [put_row' mp sm,if_pos h]
  rw [back rfl] at t1
  rw [back rows.symm,←pY.red j',←jj,pY.red j] at t2
  have t := t1.trans t2.symm
  unfold above at t
  rw [put_row mp rm rm,put_row mp rm rm,if_pos rfl,if_pos rfl] at t
  have h := row_rigid hp (lift_spec hp po (row_per (sys.1 x hx).1 r) off).1 t
  rwa [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt il'] at h

theorem image_bound {α β : Type} {A : List α} {B : List β} (nd : A.Nodup) (f : α → β)
    (s : ∀ x∈A, f x∈B) (inj : ∀ x∈A, ∀ y∈A, f x=f y → x=y) : A.length≤B.length := by
  induction A generalizing B with
  | nil => simp
  | cons c A ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    have m := s c (by simp)
    have h := ih q (B:=B.erase (f c)) (fun x hx => (List.mem_erase_of_ne (by
        intro e
        exact p (inj x (by simp [hx]) c (by simp) e ▸ hx))).mpr (s x (by simp [hx])))
      (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
    rw [List.length_erase_of_mem m] at h
    have : 0<B.length := List.length_pos_of_mem m
    simp only [List.length_cons];omega

theorem cell_of_mem (sys : CellSystem m p C) (w : W) :
    ∃ c, Per w (m*p) → 0<height m p w → c∈C ∧ ∃ i, SameCell m p (R c i) w := by
  by_cases h : Per w (m*p) ∧ 0<height m p w
  · obtain ⟨c,hc,g⟩ := sys.2.2 w h.1 h.2
    exact ⟨c,fun _ _ => ⟨hc,g⟩⟩
  exact ⟨w,fun a b => absurd ⟨a,b⟩ h⟩

theorem chain_up (hp : Prime p) (po : p%2=1) (sys : CellSystem (p^k) p C) (ht : 2≤t) (tm : t≤p^k)
    (cap : 2*t≤p*(p^k-t+1)) :
    ∃ up : W → W, (∀ d∈C, height (p^k) p d+1=t → Per (up d) (p^k*p) ∧ height (p^k) p (up d)=t ∧
      ∃ r, r<p^k ∧ On (p^k) p (up d) r ∧ ¬On (p^k) p d r ∧
        SameCell (p^k) p d (jump (p^k) p r (up d))) ∧
    (∀ d∈C, ∀ e∈C, height (p^k) p d+1=t → height (p^k) p e+1=t →
      (∃ i, SameCell (p^k) p (R (up d) i) (up e)) → d=e) := by
  have mp := pow_pos' hp k
  have pp : 0<p := by have := hp.1;omega
  let m := p^k
  let X := C.filter (fun c => decide (height m p c+1=t))
  let Y := C.filter (fun c => decide (height m p c=t))
  have mX {c} : c∈X ↔ c∈C ∧ height m p c+1=t := by simp [X]
  have mY {c} : c∈Y ↔ c∈C ∧ height m p c=t := by simp [Y]
  have nC := system_nodup sys
  let E : List (W × Nat × Nat) := X.flatMap (fun d => (quietRows m p d).flatMap (fun r =>
    (List.range p).map (fun i => (d,r,i))))
  have mE {e} : e∈E ↔ e.1∈X ∧ (e.2.1<m ∧ ¬On m p e.1 e.2.1) ∧ e.2.2<p := by
    obtain ⟨d,r,i⟩ := e
    simp only [E,List.mem_flatMap,List.mem_map,List.mem_range,mem_quiet]
    constructor
    · rintro ⟨d',h1,r',h2,i',h3,h4⟩
      injection h4 with a b;injection b with b c
      subst a b c
      exact ⟨h1,h2,h3⟩
    rintro ⟨h1,h2,h3⟩
    exact ⟨d,h1,r,h2,i,h3,rfl⟩
  have nE : E.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro d _
      apply List.pairwise_flatMap.mpr
      constructor
      · intro r _
        apply List.pairwise_map.mpr
        exact List.nodup_range.imp (fun h e => h (by simpa using e))
      apply (List.filter_sublist.nodup List.nodup_range : (quietRows m p d).Nodup).imp
      intro r r' h x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact h (by have := congrArg (fun z => z.2.1) e;simpa using this)
    apply (List.filter_sublist.nodup nC : X.Nodup).imp
    intro d d' h x hx y hy e
    obtain ⟨_,_,h1⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h1
    obtain ⟨_,_,h2⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h2
    exact h (by have := congrArg (fun z => z.1) e;simpa using this)
  let rep : W → W := fun w => Classical.choose (cell_of_mem sys w)
  have repS {w} (a : Per w (m*p)) (b : 0<height m p w) : rep w∈C ∧ ∃ i, SameCell m p (R (rep w) i) w :=
    Classical.choose_spec (cell_of_mem sys w) a b
  have spec : ∀ e∈E, Per (above m p e) (m*p) ∧ height m p (above m p e)=t ∧
      On m p (above m p e) e.2.1 ∧ jump m p e.2.1 (above m p e)=e.1 := by
    intro e he
    obtain ⟨h1,h2,_⟩ := mE.mp he
    have g := above_spec hp po mp (sys.1 _ (mX.mp h1).1).1 h2.1 h2.2 e.2.2
    refine ⟨g.1,?_,g.2.2.1,g.2.2.2⟩
    rw [←(mX.mp h1).2];exact g.2.1
  have repE : ∀ e∈E, rep (above m p e)∈Y ∧ ∃ i, SameCell m p (R (rep (above m p e)) i) (above m p e) := by
    intro e he
    obtain ⟨a,b,_⟩ := spec e he
    obtain ⟨h1,i,h2⟩ := repS a (by omega)
    refine ⟨mY.mpr ⟨h1,?_⟩,i,h2⟩
    rw [←height_rot hp mp (sys.1 _ h1).1 i,cell_height hp po h2,b]
  have M := Allocation.allocate (X:=X) (Y:=Y) (R:=fun x y => ∃ e∈E, e.1=x ∧ rep (above m p e)=y)
    (List.filter_sublist.nodup nC) (List.filter_sublist.nodup nC) E (fun e => e.1)
    (fun e => rep (above m p e))
    (fun e he => ⟨(mE.mp he).1,(repE e he).1,e,he,rfl,rfl⟩)
    (p*(m-t+1)) (2*t) 1 (Nat.mul_pos pp (by omega)) (by rw [Nat.one_mul];exact cap)
    (by
      intro d hd
      have count : (quietRows m p d).length=m-t+1 := by
        have a := quiet_count (m:=m) (p:=p) (x:=d)
        have b := (mX.mp hd).2
        have c : t≤m := tm
        omega
      let F := (quietRows m p d).flatMap (fun r => (List.range p).map (fun i => (d,r,i)))
      have lF : F.length=p*(m-t+1) := by
        have : ∀ L : List Nat, (L.flatMap (fun r => (List.range p).map (fun i => (d,r,i)))).length
            =p*L.length := by
          intro L
          induction L with
          | nil => simp
          | cons a L ih =>
            rw [List.flatMap_cons,List.length_append,ih]
            simp [Nat.mul_add,Nat.add_comm]
        rw [←count];exact this _
      rw [←lF]
      apply image_bound (f:=id) (inj:=fun _ _ _ _ h => h)
      · apply List.pairwise_flatMap.mpr
        constructor
        · intro r _
          apply List.pairwise_map.mpr
          exact List.nodup_range.imp (fun h e => h (by simpa using e))
        apply (List.filter_sublist.nodup List.nodup_range : (quietRows m p d).Nodup).imp
        intro r r' h x hx y hy e
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        exact h (by have := congrArg (fun z => z.2.1) e;simpa using this)
      intro e he
      obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Allocation.mem.mpr ⟨mE.mpr ⟨hd,mem_quiet.mp hr,List.mem_range.mp hi⟩,rfl⟩)
    (by
      intro y hy
      have py := (sys.1 y (mY.mp hy).1).1
      let B : List (Nat × Bool) := (activeRows m p y).flatMap (fun s => [(s,true),(s,false)])
      have lB : B.length=2*t := by
        have : ∀ L : List Nat, (L.flatMap (fun s => [(s,true),(s,false)])).length=2*L.length := by
          intro L
          induction L with
          | nil => rfl
          | cons a L ih => rw [List.flatMap_cons,List.length_append,ih];simp;omega
        rw [←(mY.mp hy).2];exact this _
      have ex : ∀ e : W × Nat × Nat, ∃ j, (∃ i, SameCell m p (R y i) (above m p e)) →
          SameCell m p (R y j) (above m p e) := by
        intro e
        by_cases h : ∃ i, SameCell m p (R y i) (above m p e)
        · obtain ⟨i,h⟩ := h;exact ⟨i,fun _ => h⟩
        exact ⟨0,fun g => absurd g h⟩
      let J := fun e => Classical.choose (ex e)
      have hJ {e} (he : e∈E) (h : rep (above m p e)=y) : SameCell m p (R y (J e)) (above m p e) :=
        Classical.choose_spec (ex e) (h ▸ (repE e he).2)
      rw [←lB]
      apply image_bound (Allocation.nd nE _)
        (f:=fun e => ((e.2.1+J e)%m,P (row m (above m p e) e.2.1) p))
      · intro e he
        obtain ⟨h1,h2⟩ := Allocation.mem.mp he
        have g := hJ h1 h2
        have rm := (mE.mp h1).2.1.1
        have o := (cell_on hp po g rm).mpr (spec e h1).2.2.1
        apply List.mem_flatMap.mpr
        refine ⟨(e.2.1+J e)%m,mem_active.mpr ⟨Nat.mod_lt _ mp,?_⟩,?_⟩
        · unfold On at o ⊢
          rw [row_rot,Nat.add_comm (J e),row_red] at o
          exact (rot_active pp (row_per py _) _).mp o
        cases P (row m (above m p e) e.2.1) p <;> simp
      rintro ⟨d,r,i⟩ he ⟨d',r',i'⟩ he' h
      obtain ⟨h1,h2⟩ := Allocation.mem.mp he
      obtain ⟨h1',h2'⟩ := Allocation.mem.mp he'
      have a := mE.mp h1
      have a' := mE.mp h1'
      injection h with q1 q2
      obtain ⟨e1,e2,e3⟩ := above_inj hp po sys py (mX.mp a.1).1 (mX.mp a'.1).1 a.2.1.1 a'.2.1.1
        a.2.1.2 a'.2.1.2 a.2.2 a'.2.2 (hJ h1 h2) (hJ h1' h2') q1 q2
      exact Prod.ext e1 (Prod.ext e2 e3))
  obtain ⟨f,ok,inj⟩ := M
  have ex : ∀ d, ∃ u, d∈X → ∃ e∈E, e.1=d ∧ u=above m p e ∧ f d=some (rep u,0) := by
    intro d
    by_cases h : d∈X
    · obtain ⟨⟨y,l⟩,hy,h1,e,he,h2,h3⟩ := ok d h
      have l0 := (Allocation.copyMem.mp hy).2
      refine ⟨above m p e,fun _ => ⟨e,he,h2,rfl,?_⟩⟩
      rw [h1,h3]
      have : l=0 := by simp at l0;exact l0
      rw [this]
    exact ⟨d,fun g => absurd g h⟩
  refine ⟨fun d => Classical.choose (ex d),?_,?_⟩
  · intro d hd ht
    obtain ⟨e,he,h1,h2,_⟩ := Classical.choose_spec (ex d) (mX.mpr ⟨hd,ht⟩)
    obtain ⟨s1,s2,s3,s4⟩ := spec e he
    dsimp only
    rw [h2]
    have q := (mE.mp he).2.1
    refine ⟨s1,s2,e.2.1,q.1,s3,by rw [←h1];exact q.2,?_⟩
    change SameCell m p d (jump m p _ _)
    rw [s4,h1];exact cell_refl (sys.1 d hd).1
  intro d hd e he hd' he' ⟨i,h⟩
  have dX := mX.mpr ⟨hd,hd'⟩
  have eX := mX.mpr ⟨he,he'⟩
  obtain ⟨a,ha,_,h2,h3⟩ := Classical.choose_spec (ex d) dX
  obtain ⟨b,hb,_,g2,g3⟩ := Classical.choose_spec (ex e) eX
  apply inj d dX e eX
  rw [h3,g3]
  dsimp only at h
  rw [h2,g2] at h ⊢
  obtain ⟨r1,j1,k1⟩ := repE a ha
  obtain ⟨r2,j2,k2⟩ := repE b hb
  have c := cell_trans hp po (cell_rot hp po mp k1 i) h
  obtain ⟨l,k3⟩ := rot_cell_symm hp po mp (sys.1 _ (mY.mp r2).1).1 k2
  have c2 := cell_trans hp po (cell_rot hp po mp c l) k3
  rw [rr,rr] at c2
  have := system_unique hp po mp sys (mY.mp r1).1 (mY.mp r2).1 c2
  rw [this]
end RowCell
#print axioms RowCell.chain_up

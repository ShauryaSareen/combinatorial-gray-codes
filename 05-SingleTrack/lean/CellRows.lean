import CellDefs
set_option linter.unusedVariables false
namespace RowCell
open DD RowPair LocalCube
open scoped Classical
variable {m p n d q k r s i : Nat} {x y u v w : W}

theorem row_per (h : Per x (m*p)) (r) : Per (row m x r) p := by
  funext j
  change x (r+m*(p+j))=x (r+m*j)
  rw [Nat.mul_add,Nat.add_left_comm,h.atAdd]

theorem row_rot (x : W) (i r) : row m (R x i) r = row m x (i+r) := by
  funext j
  simp only [row,R,Nat.add_assoc]

theorem row_shift (x : W) (r k) : row m x (r+m*k)=R (row m x r) k := by
  funext j
  simp only [row,R,Nat.mul_add,Nat.add_assoc]

theorem row_red (x : W) (r) : row m x r=R (row m x (r%m)) (r/m) := by
  rw [←row_shift,Nat.mod_add_div]

theorem word_ext (mp : 0<m) (h : ∀ r, r<m → row m x r=row m y r) : x=y := by
  funext i
  have e := congrFun (h (i%m) (Nat.mod_lt _ mp)) (i/m)
  simpa only [row,Nat.mod_add_div] using e

theorem per_of_rows (mp : 0<m) (h : ∀ r, r<m → Per (row m x r) p) : Per x (m*p) := by
  apply word_ext mp
  intro r rm
  rw [row_rot,Nat.add_comm,row_shift]
  exact h r rm

theorem mate_link (hp : Prime p) (po : p%2=1) (a : Active p x) : Link p x (mate p x) := by
  have h : ∃ y, Link p x y := covers hp po a
  rw [mate,dif_pos h]
  exact Classical.choose_spec h

theorem mate_const (h : ¬Active p x) : mate p x=x := by
  rw [mate,dif_neg]
  rintro ⟨_,l⟩
  exact h l.1

theorem mate_eq (hp : Prime p) (po : p%2=1) (l : Link p x y) : mate p x=y :=
  unique hp (mate_link hp po l.1) l

theorem mate_mate (hp : Prime p) (po : p%2=1) (x) : mate p (mate p x)=x := by
  by_cases a : Active p x
  · exact mate_eq hp po ((matching hp po).2 _ _ (mate_link hp po a)).1
  rw [mate_const a,mate_const a]

theorem mate_active (hp : Prime p) (po : p%2=1) (x) : Active p (mate p x) ↔ Active p x := by
  by_cases a : Active p x
  · exact ⟨fun _ => a,fun _ => (mate_link hp po a).2.1⟩
  rw [mate_const a]

theorem mate_per (hp : Prime p) (po : p%2=1) (h : Per x p) : Per (mate p x) p := by
  by_cases a : Active p x
  · exact (mate_link hp po a).2.1.1
  rw [mate_const a];exact h

theorem rot_active (pp : 0<p) (h : Per x p) (i) : Active p (R x i) ↔ Active p x := by
  refine ⟨fun a => ?_,fun a => active_rot pp a i⟩
  have b := active_rot pp a (p-i%p)
  have l := Nat.mod_lt i pp
  rwa [←h.red i,rr,Nat.add_sub_of_le (by omega),show R x p=x from h] at b

theorem mate_rot (hp : Prime p) (po : p%2=1) (h : Per x p) (i) :
    mate p (R x i)=R (mate p x) i := by
  have pp : 0<p := by have := hp.1;omega
  by_cases a : Active p x
  · exact mate_eq hp po (equivariant hp (mate_link hp po a) i)
  rw [mate_const a,mate_const (fun b => a ((rot_active pp h i).mp b))]

theorem mate_parity (hp : Prime p) (po : p%2=1) (a : Active p x) : P x p≠P (mate p x) p :=
  flip_parity (edge hp (mate_link hp po a))

theorem cancel_mod (mp : 0<m) (i a b : Nat) : (i+a)%m=(i+b)%m ↔ a%m=b%m := by
  constructor
  · intro h
    have l := Nat.mod_lt i mp
    have aux : ∀ c, (m-i%m+(i+c)%m)%m=c%m := by
      intro c
      rw [Nat.add_mod_mod,←Nat.add_assoc]
      have e : (m-i%m+i)%m=0 := by
        rw [←Nat.add_mod_mod,Nat.sub_add_cancel (by omega),Nat.mod_self]
      rw [←Nat.mod_add_mod,e,Nat.zero_add]
    rw [←aux a,h,aux b]
  intro h
  rw [←Nat.add_mod_mod,h,Nat.add_mod_mod]

theorem edge_of_row (mp : 0<m) (px : Per x (m*p)) (py : Per y (m*p)) (rm : r<m)
    (e : Edge (row m x r) (row m y r) p) (same : ∀ s, s<m → s≠r → row m x s=row m y s) :
    Edge x y (m*p) := by
  obtain ⟨j,jp,ne,eq⟩ := e
  refine ⟨r+m*j,?_,ne,?_⟩
  · calc r+m*j < m+m*j := by omega
      _ = m*(j+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ m*p := Nat.mul_le_mul_left _ jp
  intro i il ne
  by_cases c : i%m=r
  · have b := eq (i/m) (Nat.div_lt_of_lt_mul il) (fun e => ne (by rw [←c,←e,Nat.mod_add_div]))
    simpa only [row,←c,Nat.mod_add_div] using b
  have b := congrFun (same (i%m) (Nat.mod_lt _ mp) c) (i/m)
  simpa only [row,Nat.mod_add_div] using b

theorem row_of_edge (mp : 0<m) (px : Per x (m*p)) (py : Per y (m*p)) (e : Edge x y (m*p)) :
    ∃ r, r<m ∧ Edge (row m x r) (row m y r) p ∧ ∀ s, s<m → s≠r → row m x s=row m y s := by
  obtain ⟨i,il,ne,eq⟩ := e
  have ip := Nat.div_lt_of_lt_mul il
  have lt {s j} (sm : s<m) (jp : j<p) : s+m*j<m*p :=
    calc s+m*j < m+m*j := by omega
      _ = m*(j+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ m*p := Nat.mul_le_mul_left _ jp
  have dv {s j} (sm : s<m) : (s+m*j)%m=s ∧ (s+m*j)/m=j := by
    constructor
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  have rm := Nat.mod_lt i mp
  refine ⟨i%m,rm,⟨i/m,ip,by simpa only [row,Nat.mod_add_div] using ne,?_⟩,?_⟩
  · intro j jp jn
    exact eq _ (lt rm jp) (fun e => jn (by rw [←e,(dv rm).2]))
  intro s sm sn
  have h : EqP (row m x s) (row m y s) p := by
    intro j jp
    exact eq _ (lt sm jp) (fun e => sn (by rw [←e,(dv sm).1]))
  exact h.all (row_per px s) (row_per py s) (Nat.lt_of_le_of_lt (Nat.zero_le _) ip)

/-- Row s of a turned word, for every s, wrapped rows included. -/
theorem turn_row' (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (r s) :
    row m (turn m p r x) s = if s%m=r%m then mate p (row m x s) else row m x s := by
  have a (j) : (s+m*j)%m=s%m := Nat.add_mul_mod_self_left _ _ _
  have b (j) : (s+m*j)/m=s/m+j := Nat.add_mul_div_left _ _ mp
  funext j
  by_cases h : s%m=r%m
  · rw [if_pos h,row_red x s,mate_rot hp po (row_per px _)]
    simp only [row,turn,a,b,h,if_true,R]
  rw [if_neg h]
  simp only [row,turn,a,h,if_false]

theorem turn_row (mp : 0<m) (rm : r<m) (sm : s<m) :
    row m (turn m p r x) s = if s=r then mate p (row m x r) else row m x s := by
  have a (j) : (s+m*j)%m=s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  have b (j) : (s+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  funext j
  by_cases h : s=r
  · subst s
    rw [if_pos rfl]
    simp only [row,turn,a,b,Nat.mod_eq_of_lt rm,if_true]
  rw [if_neg h]
  simp only [row,turn,a,Nat.mod_eq_of_lt rm,h,if_false]

theorem turn_per (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (r) :
    Per (turn m p r x) (m*p) := by
  apply per_of_rows mp
  intro s sm
  rw [turn_row' hp po mp px]
  split
  · exact mate_per hp po (row_per px s)
  exact row_per px s

theorem turn_edge (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (px : Per x (m*p))
    (a : On m p x r) : Edge x (turn m p r x) (m*p) := by
  apply edge_of_row mp px (turn_per hp po mp px r) rm
  · rw [turn_row mp rm rm,if_pos rfl]
    exact edge hp (mate_link hp po a)
  intro s sm ne
  rw [turn_row mp rm sm,if_neg ne]

theorem turn_turn (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (px : Per x (m*p)) :
    turn m p r (turn m p r x)=x := by
  apply word_ext mp
  intro s sm
  rw [turn_row mp rm sm]
  by_cases h : s=r
  · rw [if_pos h,turn_row mp rm rm,if_pos rfl,mate_mate hp po,h]
  rw [if_neg h,turn_row mp rm sm,if_neg h]

theorem turn_rot (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (i r) :
    turn m p r (R x i)=R (turn m p (i+r) x) i := by
  apply word_ext mp
  intro s _
  rw [turn_row' hp po mp (px.rot i),row_rot,row_rot,turn_row' hp po mp px]
  simp only [cancel_mod mp i s r]

theorem turn_comm (mp : 0<m) (rm : r<m) (sm : s<m) (ne : r≠s) :
    turn m p r (turn m p s x)=turn m p s (turn m p r x) := by
  apply word_ext mp
  intro t tm
  simp only [turn_row mp rm tm,turn_row mp sm tm,turn_row mp sm rm,turn_row mp rm sm,
    if_neg ne,if_neg ne.symm]
  by_cases a : t=r
  · subst t; simp only [if_true,if_neg ne]
  simp only [if_neg a]

theorem turn_cell (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (px : Per x (m*p)) :
    SameCell m p x (turn m p r x) := by
  refine ⟨px,turn_per hp po mp px r,?_⟩
  intro s sm
  rw [turn_row mp rm sm]
  by_cases h : s=r
  · rw [if_pos h,h];exact .inr rfl
  rw [if_neg h];exact .inl rfl

theorem turn_on (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (sm : s<m) :
    On m p (turn m p r x) s ↔ On m p x s := by
  unfold On
  rw [turn_row mp rm sm]
  by_cases h : s=r
  · rw [if_pos h,h];exact mate_active hp po _
  rw [if_neg h]

theorem contact_turn (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (px : Per x (m*p))
    (py : Per y (m*p)) (e : Edge x y (m*p)) (same : row m x r=row m y r) :
    Edge (turn m p r x) (turn m p r y) (m*p) := by
  obtain ⟨s,sm,f,g⟩ := row_of_edge mp px py e
  have ne : s≠r := by
    rintro rfl
    rw [same] at f
    obtain ⟨_,_,a,_⟩ := f
    exact a rfl
  apply edge_of_row mp (turn_per hp po mp px r) (turn_per hp po mp py r) sm
  · rw [turn_row mp rm sm,turn_row mp rm sm,if_neg ne,if_neg ne];exact f
  intro t tm tn
  rw [turn_row mp rm tm,turn_row mp rm tm]
  by_cases h : t=r
  · rw [if_pos h,if_pos h,same]
  rw [if_neg h,if_neg h];exact g t tm tn

theorem cell_refl (px : Per x (m*p)) : SameCell m p x x := ⟨px,px,fun _ _ => .inl rfl⟩

theorem cell_symm (hp : Prime p) (po : p%2=1) (h : SameCell m p x y) : SameCell m p y x := by
  refine ⟨h.2.1,h.1,fun r rm => ?_⟩
  rcases h.2.2 r rm with e|e
  · exact .inl e.symm
  right;rw [e,mate_mate hp po]

theorem cell_trans (hp : Prime p) (po : p%2=1) (h : SameCell m p x y) (g : SameCell m p y w) :
    SameCell m p x w := by
  refine ⟨h.1,g.2.1,fun r rm => ?_⟩
  rcases h.2.2 r rm with e|e <;> rcases g.2.2 r rm with f|f <;> rw [f,e]
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  left;exact mate_mate hp po _

theorem cell_all (hp : Prime p) (po : p%2=1) (mp : 0<m) (h : SameCell m p x y) (r) :
    row m y r=row m x r ∨ row m y r=mate p (row m x r) := by
  rw [row_red y,row_red x r,mate_rot hp po (row_per h.1 _)]
  rcases h.2.2 (r%m) (Nat.mod_lt _ mp) with e|e
  · left;rw [e]
  right;rw [e]

theorem cell_rot (hp : Prime p) (po : p%2=1) (mp : 0<m) (h : SameCell m p x y) (i) :
    SameCell m p (R x i) (R y i) := by
  refine ⟨h.1.rot i,h.2.1.rot i,fun r _ => ?_⟩
  rw [row_rot,row_rot]
  exact cell_all hp po mp h _

theorem cell_on (hp : Prime p) (po : p%2=1) (h : SameCell m p x y) (rm : r<m) :
    On m p x r ↔ On m p y r := by
  unfold On
  rcases h.2.2 r rm with e|e
  · rw [e]
  rw [e,mate_active hp po]

theorem cell_active (hp : Prime p) (po : p%2=1) (h : SameCell m p x y) :
    activeRows m p x=activeRows m p y := by
  apply List.filter_congr
  intro r hr
  exact decide_eq_decide.mpr (cell_on hp po h (List.mem_range.mp hr))

theorem cell_height (hp : Prime p) (po : p%2=1) (h : SameCell m p x y) :
    height m p x=height m p y := by rw [height,height,cell_active hp po h]

theorem mem_active : r∈activeRows m p x ↔ r<m ∧ On m p x r := by
  simp [activeRows]

theorem height_pos : 0<height m p x ↔ ∃ r, r<m ∧ On m p x r := by
  rw [height,List.length_pos_iff_exists_mem]
  simp only [mem_active]

theorem shift_count (f : Nat → Bool) (e : f m=f 0) :
    ((List.range m).filter (fun r => f (r+1))).length=((List.range m).filter f).length := by
  have a := congrArg (fun L => (L.filter f).length) (List.range_succ (n:=m))
  have b := congrArg (fun L => (L.filter f).length) (List.range_succ_eq_map (n:=m))
  rw [List.range_succ] at b
  simp only [List.filter_append,List.length_append,List.filter_cons,List.filter_nil,
    List.filter_map,Function.comp_def,e] at b
  cases h : f 0 <;> simp [h] at b <;> omega

theorem height_rot (hp : Prime p) (mp : 0<m) (px : Per x (m*p)) (i) : height m p (R x i)=height m p x := by
  have pp : 0<p := by have := hp.1;omega
  have one {y : W} (py : Per y (m*p)) : height m p (R y 1)=height m p y := by
    unfold height activeRows
    have g := shift_count (m:=m) (fun r => decide (On m p y r)) (by
      apply decide_eq_decide.mpr
      have e := row_shift (m:=m) y 0 1
      rw [Nat.zero_add,Nat.mul_one] at e
      unfold On
      rw [e];exact rot_active pp (row_per py 0) 1)
    rw [←g]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [On,row_rot,Nat.add_comm 1 r]
  induction i with
  | zero => rw [r0]
  | succ i ih => rw [←rr,one (px.rot i),ih]

theorem base_row (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (s) :
    row m (base m p x) s = if P (row m x s) p=false then mate p (row m x s) else row m x s := by
  have a (j) : (s+m*j)%m=s%m := Nat.add_mul_mod_self_left _ _ _
  have b (j) : (s+m*j)/m=s/m+j := Nat.add_mul_div_left _ _ mp
  have e : P (row m x s) p=P (row m x (s%m)) p := by
    rw [row_red x s,(row_per px _).par]
  funext j
  rw [e]
  by_cases h : P (row m x (s%m)) p=false
  · rw [if_pos h,row_red x s,mate_rot hp po (row_per px _)]
    simp only [row,base,a,b,R]
    rw [if_pos h]
  rw [if_neg h]
  simp only [row,base,a]
  rw [if_neg h]

theorem base_per (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) :
    Per (base m p x) (m*p) := by
  apply per_of_rows mp
  intro s _
  rw [base_row hp po mp px]
  split
  · exact mate_per hp po (row_per px s)
  exact row_per px s

theorem base_rot (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (i) :
    base m p (R x i)=R (base m p x) i := by
  apply word_ext mp
  intro s _
  rw [base_row hp po mp (px.rot i),row_rot,row_rot,base_row hp po mp px]

theorem cell_base (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) :
    SameCell m p x (base m p x) := by
  refine ⟨px,base_per hp po mp px,fun r _ => ?_⟩
  rw [base_row hp po mp px]
  split
  · exact .inr rfl
  exact .inl rfl

theorem cell_iff (hp : Prime p) (po : p%2=1) (mp : 0<m) (px : Per x (m*p)) (py : Per y (m*p)) :
    SameCell m p x y ↔ base m p x=base m p y := by
  constructor
  · intro h
    apply word_ext mp
    intro r rm
    rw [base_row hp po mp px,base_row hp po mp py]
    rcases h.2.2 r rm with e|e
    · rw [e]
    rw [e]
    by_cases a : Active p (row m x r)
    · have g := mate_parity hp po a
      rw [mate_mate hp po]
      revert g
      cases P (row m x r) p <;> cases P (mate p (row m x r)) p <;> simp
    simp only [mate_const a]
  intro h
  exact cell_trans hp po (cell_base hp po mp px) (h ▸ cell_symm hp po (cell_base hp po mp py))
end RowCell

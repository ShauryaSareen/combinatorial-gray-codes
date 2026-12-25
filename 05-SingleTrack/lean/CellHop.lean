import CellGeometry
set_option linter.unusedVariables false
/-! The second Gray neighbour of a row (`hop`) and its word version (`jump`).
Reading least rotations in reflected Gray order, an odd row is matched to its
successor and hops to its predecessor; an even row the other way round. -/
namespace RowCell
open DD RowPair LocalCube
open scoped Classical
variable {m p n d q k r s i j : Nat} {c x y u v w z : W}

def one : W := fun _ => true

/-- x to its Gray neighbour that is not its partner -/
def Step (p : Nat) (x y : W) : Prop :=
  (P x p=true ∧ Next p y x) ∨ (P x p=false ∧ Next p x y)
def HopLink (p : Nat) (x y : W) : Prop := Active p x ∧ ∃ i, Step p (R x i) (R y i)

theorem zero_lt (h : Per x p) (ne : x≠zero) : zero≺x := by
  apply LeG.strict _ (Ne.symm ne)
  intro l
  obtain ⟨_,e⟩ := nzAbove l
  contradiction
theorem lt_one (s : Small x) (ne : x≠one) : x≺one := by
  apply fbit _ rfl
  apply Bool.eq_false_iff.mpr
  intro e
  apply ne
  funext i
  have h := lead1 e (s i)
  simpa [R,one] using h

theorem has_pred (pp : 0<p) (h : Per x p) (s : Small x) (ne : x≠zero) : ∃ y, Next p y x := by
  obtain ⟨l,m,h1,w⟩ := brgc pp
  obtain ⟨A,B,e⟩ := List.append_of_mem ((m x).mpr ⟨h,s⟩)
  subst e
  have v := (m zero).mpr ⟨rfl,fun _ => irr _⟩
  have lt := zero_lt h ne
  rw [List.pairwise_append] at h1
  by_cases ae : A=[]
  · subst A
    have e : zero∈B := (List.mem_cons.mp (by simpa using v : zero∈x::B)).resolve_left (Ne.symm ne)
    have l := List.pairwise_cons.mp h1.2.1 |>.1 _ e
    exact False.elim (lt.le ((rank_lt h (show Per zero p from rfl) pp).mp l))
  have ex : ∃ L y, A=L++[y] := ⟨_,_,(List.dropLast_concat_getLast ae).symm⟩
  obtain ⟨L,y,rfl⟩ := ex
  exact ⟨y,w _ _ L B (by simp)⟩

theorem has_succ (pp : 0<p) (h : Per x p) (s : Small x) (ne : x≠one) : ∃ y, Next p x y := by
  obtain ⟨l,m,h1,w⟩ := brgc pp
  obtain ⟨A,B,e⟩ := List.append_of_mem ((m x).mpr ⟨h,s⟩)
  subst e
  have v := (m one).mpr ⟨rfl,fun _ => irr _⟩
  have lt := lt_one s ne
  rw [List.pairwise_append] at h1
  cases B with
  | nil =>
    have e : one∈A := (List.mem_append.mp v).resolve_right
      (fun k => ne (List.mem_singleton.mp k).symm)
    have l := h1.2.2 _ e x (by simp)
    exact False.elim (lt.le ((rank_lt (show Per one p from rfl) h pp).mp l))
  | cons z B => exact ⟨z,w _ _ A B rfl⟩

theorem next_left (h : Next p x z) (g : Next p y z) : x=y :=
  LeG.antisym (fun c => g.gap x h.px h.sx c h.lt) (fun c => h.gap y g.px g.sx c g.lt)
theorem next_right (h : Next p x y) (g : Next p x z) : y=z :=
  LeG.antisym (fun c => h.gap z g.py g.sy g.lt c) (fun c => g.gap y h.py h.sy h.lt c)

theorem zero_const : ¬Active p zero := fun a => a.2 (fun _ => rfl)
theorem one_const : ¬Active p one := fun a => a.2 (fun _ => rfl)
theorem const_cases (h : Constant x) : x=zero ∨ x=one := by
  cases e : x 0 with
  | false => left;funext i;exact (h i).trans e
  | true => right;funext i;exact (h i).trans e
theorem active_iff (h : Per x p) : Active p x ↔ x≠zero ∧ x≠one := by
  constructor
  · intro a
    exact ⟨fun e => zero_const (p:=p) (e ▸ a),fun e => one_const (p:=p) (e ▸ a)⟩
  rintro ⟨a,b⟩
  exact ⟨h,fun c => (const_cases c).elim a b⟩

theorem step_exists (pp : 0<p) (a : Active p x) (s : Small x) : ∃ y, Step p x y := by
  have ne := (active_iff a.1).mp a
  cases e : P x p with
  | true =>
    obtain ⟨y,h⟩ := has_pred pp a.1 s ne.1
    exact ⟨y,.inl ⟨e,h⟩⟩
  | false =>
    obtain ⟨y,h⟩ := has_succ pp a.1 s ne.2
    exact ⟨y,.inr ⟨e,h⟩⟩

theorem step_unique (h : Step p x y) (g : Step p x z) : y=z := by
  rcases h with ⟨a,u⟩|⟨a,u⟩ <;> rcases g with ⟨b,v⟩|⟨b,v⟩
  · exact next_left u v
  · rw [a] at b;contradiction
  · rw [a] at b;contradiction
  exact next_right u v

theorem step_small (h : Step p x y) : Small x ∧ Small y ∧ Per x p ∧ Per y p := by
  rcases h with ⟨_,u⟩|⟨_,u⟩
  · exact ⟨u.sy,u.sx,u.py,u.px⟩
  exact ⟨u.sx,u.sy,u.px,u.py⟩

theorem step_edge (hp : Prime p) (h : Step p x y) : Edge x y p := by
  rcases h with ⟨_,u⟩|⟨_,u⟩
  · exact back (next_prime u hp)
  exact next_prime u hp

theorem step_symm (hp : Prime p) (h : Step p x y) : Step p y x := by
  have f := flip_parity (step_edge hp h)
  rcases h with ⟨a,u⟩|⟨a,u⟩
  · right;refine ⟨?_,u⟩
    rw [a] at f
    exact Bool.eq_false_iff.mpr f.symm
  left;refine ⟨?_,u⟩
  rw [a] at f
  cases b : P y p with
  | true => rfl
  | false => exact False.elim (f b.symm)

/-- Undo a rotation of a periodic row. -/
theorem unrot (pp : 0<p) (h : Per x p) (i) : R (R x i) (p-i%p)=x := by
  have l := Nat.mod_lt i pp
  rw [←h.red i,rr,Nat.add_sub_of_le (by omega)]
  exact h
theorem per_unrot (pp : 0<p) (h : Per (R x i) p) (g : Per x n) (n0 : 0<n) (dv : p ∣ n) : Per x p := by
  have e := undo_rot n0 g i
  obtain ⟨j,e⟩ := e
  rw [←e];exact h.rot j

theorem link_exists (hp : Prime p) (a : Active p x) : ∃ y, Per y p ∧ HopLink p x y := by
  have pp : 0<p := by have := hp.1;omega
  obtain ⟨i,_,s⟩ := leastRot a.1 pp
  obtain ⟨y,h⟩ := step_exists pp (active_rot pp a i) s
  have py := (step_small h).2.2.2
  refine ⟨R y (p-i%p),py.rot _,a,i%p,?_⟩
  have l := Nat.mod_lt i pp
  rw [a.1.red,rr,Nat.sub_add_cancel (by omega),show R y p=y from py]
  exact h

theorem link_unique (hp : Prime p) (py : Per y p) (pz : Per z p)
    (h : HopLink p x y) (g : HopLink p x z) : y=z := by
  have pp : 0<p := by have := hp.1;omega
  obtain ⟨a,i,u⟩ := h
  obtain ⟨_,j,v⟩ := g
  have e := unique_min hp a (step_small u).1 (step_small v).1
  rw [←a.1.red i,←py.red i,e] at u
  rw [←a.1.red j,←pz.red j] at v
  have t := congrArg (fun w => R w (p-(j%p)%p)) (step_unique u v)
  simpa only [unrot pp py,unrot pp pz] using t

/-- The other Gray neighbour of a row. Constants are fixed. -/
noncomputable def hop (p : Nat) (x : W) : W :=
  if h : ∃ y, Per y p ∧ HopLink p x y then Classical.choose h else x

theorem hop_link (hp : Prime p) (a : Active p x) : Per (hop p x) p ∧ HopLink p x (hop p x) := by
  have h := link_exists hp a
  rw [hop,dif_pos h]
  exact Classical.choose_spec h
theorem hop_const (h : ¬Active p x) : hop p x=x := by
  rw [hop,dif_neg]
  rintro ⟨_,_,l⟩
  exact h l.1
theorem hop_eq (hp : Prime p) (py : Per y p) (h : HopLink p x y) : hop p x=y :=
  link_unique hp (hop_link hp h.1).1 py (hop_link hp h.1).2 h

theorem hop_per (hp : Prime p) (h : Per x p) : Per (hop p x) p := by
  by_cases a : Active p x
  · exact (hop_link hp a).1
  rw [hop_const a];exact h

theorem edge_unrot (pp : 0<p) (px : Per x p) (py : Per y p) (e : Edge (R x i) (R y i) p) :
    Edge x y p := by
  obtain ⟨k,l,n,t⟩ := e
  refine ⟨(i+k)%p,Nat.mod_lt _ pp,by rw [px.bit,py.bit];exact n,?_⟩
  intro j jl ne
  let r := (p-i%p+j)%p
  have q : (i+r)%p=j := by
    unfold r
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,←Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ pp)),Nat.add_mod_left,Nat.mod_eq_of_lt jl]
  have g := t r (Nat.mod_lt _ pp) (fun e => ne (by rw [e] at q; exact q.symm))
  rw [←q,px.bit,py.bit]
  exact g

theorem hop_edge (hp : Prime p) (a : Active p x) : Edge x (hop p x) p := by
  obtain ⟨py,_,i,h⟩ := hop_link hp a
  exact edge_unrot (by have := hp.1;omega) a.1 py (step_edge hp h)

theorem hop_rot (hp : Prime p) (h : Per x p) (i) : hop p (R x i)=R (hop p x) i := by
  have pp : 0<p := by have := hp.1;omega
  by_cases a : Active p x
  · obtain ⟨py,_,j,g⟩ := hop_link hp a
    apply hop_eq hp (py.rot i)
    refine ⟨active_rot pp a i,p-i%p+j,?_⟩
    rw [←rr (R x i),←rr (R (hop p x) i),unrot pp h,unrot pp py]
    exact g
  rw [hop_const a,hop_const (fun b => a ((rot_active pp h i).mp b))]

theorem hop_hop (hp : Prime p) (a : Active p x) (b : Active p (hop p x)) : hop p (hop p x)=x := by
  obtain ⟨_,_,i,g⟩ := hop_link hp a
  exact hop_eq hp a.1 ⟨b,i,step_symm hp g⟩

theorem hop_ne_mate (hp : Prime p) (po : p%2=1) (a : Active p x) : hop p x≠mate p x := by
  have pp : 0<p := by have := hp.1;omega
  intro e
  obtain ⟨_,_,i,g⟩ := hop_link hp a
  obtain ⟨_,b,j,h⟩ := mate_link hp po a
  have sx : Small (R x j) := by
    rcases h with h|h
    · exact h.2.sx
    exact h.2.sy
  have ij := unique_min hp a (step_small g).1 sx
  rw [e,←a.1.red i,←b.1.red i,ij,a.1.red,b.1.red] at g
  have f := flip_parity (step_edge hp g)
  rcases g with ⟨s,u⟩|⟨s,u⟩ <;> rcases h with ⟨t,v⟩|⟨t,v⟩
  · exact u.lt.le v.lt
  · exact f (s.trans t.symm)
  · rw [s] at t;contradiction
  exact u.lt.le v.lt

/-- a word w at the end of the path next to a constant -/
theorem end_word (hp : Prime p) (po : p%2=1) (cc : c=zero ∨ c=one) :
    ∃ w, Active p w ∧ Step p w c := by
  have p1 := hp.1
  have pp : 0<p := by omega
  have no : ∀ {a b : W}, Edge a b p → a=zero → b=one → False := by
    rintro a b ⟨k,_,_,h⟩ rfl rfl
    by_cases e : k=0
    · exact absurd (h 1 p1 (by omega)) (by simp [zero,one])
    exact absurd (h 0 pp (by omega)) (by simp [zero,one])
  rcases cc with rfl|rfl
  · obtain ⟨w,h⟩ := has_succ pp (show Per zero p from rfl) (fun _ => irr _)
      (fun e => absurd (congrFun e 0) (by simp [zero,one]))
    have e := next_prime h hp
    refine ⟨w,(active_iff h.py).mpr ⟨?_,no e rfl⟩,?_⟩
    · rintro rfl;exact irr _ h.lt
    apply step_symm hp
    exact .inr ⟨zero_parity p,h⟩
  obtain ⟨w,h⟩ := has_pred pp (show Per one p from rfl) (fun _ => irr _)
    (fun e => absurd (congrFun e 0) (by simp [zero,one]))
  have e := next_prime h hp
  refine ⟨w,(active_iff h.px).mpr ⟨fun a => no e a rfl,?_⟩,?_⟩
  · rintro rfl;exact irr _ h.lt
  apply step_symm hp
  exact .inl ⟨const_parity po (fun _ => rfl),h⟩

theorem const_rot (cc : c=zero ∨ c=one) (i) : R c i=c := by
  rcases cc with rfl|rfl <;> rfl

theorem hop_fibre (hp : Prime p) (po : p%2=1) (pc : Per c p) (cc : Constant c) :
    ∃ w, Active p w ∧ hop p w=c ∧ ∀ y, Active p y → hop p y=c → ∃ i, i<p ∧ y=R w i := by
  have pp : 0<p := by have := hp.1;omega
  have cs := const_cases cc
  obtain ⟨w,a,h⟩ := end_word hp po cs
  refine ⟨w,a,hop_eq hp pc ⟨a,0,by rw [r0,r0];exact h⟩,?_⟩
  intro y b e
  obtain ⟨_,_,i,g⟩ := hop_link hp b
  rw [e,const_rot cs] at g
  have t := step_unique (step_symm hp g) (step_symm hp h)
  refine ⟨(p-i%p)%p,Nat.mod_lt _ pp,?_⟩
  rw [a.1.red,←t,unrot pp b.1]

theorem row_connected (hp : Prime p) (po : p%2=1) (S : W → Prop)
    (a : ∀ x, Active p x → (S x ↔ S (mate p x)))
    (b : ∀ x, Active p x → (S x ↔ S (hop p x)))
    (px : Per x p) (py : Per y p) (sx : S x) : S y := by
  have pp : 0<p := by have := hp.1;omega
  have small : ∀ k, ∀ z, Active p z → Small z → value z p=k → ∀ i, (S (R z i) ↔ S zero) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro z az sz vk i
      have ne := (active_iff az.1).mp az
      obtain ⟨u,h⟩ := has_pred pp az.1 sz ne.1
      have go : S (R z i) ↔ S (R u i) := by
        cases e : P z p with
        | true =>
          rw [b _ (active_rot pp az i),hop_rot hp az.1,
            hop_eq hp h.px ⟨az,0,by rw [r0,r0];exact .inl ⟨e,h⟩⟩]
        | false =>
          have ou : P u p=true := by
            have f := flip_parity (next_prime h hp)
            rw [e] at f
            cases t : P u p with
            | true => rfl
            | false => exact False.elim (f t)
          have au : Active p u := (active_iff h.px).mpr ⟨by
            rintro rfl;rw [zero_parity] at ou;contradiction,by
            rintro rfl;exact (lt_one sz ne.2).le h.lt⟩
          rw [a _ (active_rot pp az i),mate_rot hp po az.1,
            mate_eq hp po ⟨az,au,0,by rw [r0,r0];exact .inr ⟨ou,h⟩⟩]
      rw [go]
      by_cases uz : u=zero
      · rw [uz];exact Iff.rfl
      apply ih (value u p) (by rw [←vk];exact (rank_lt h.px az.1 pp).mpr h.lt) u
        ((active_iff h.px).mpr ⟨uz,?_⟩) h.sx rfl
      rintro rfl;exact (lt_one sz ne.2).le h.lt
  have act : ∀ z, Active p z → (S z ↔ S zero) := by
    intro z az
    obtain ⟨i,_,s⟩ := leastRot az.1 pp
    have h := small _ _ (active_rot pp az i) s rfl (p-i%p)
    rwa [unrot pp az.1] at h
  have all : ∀ z, Per z p → (S z ↔ S zero) := by
    intro z pz
    by_cases az : Active p z
    · exact act z az
    by_cases z0 : z=zero
    · rw [z0]
    have z1 : z=one := Classical.byContradiction fun h => az ((active_iff pz).mpr ⟨z0,h⟩)
    obtain ⟨w,aw,h⟩ := end_word hp po (.inr rfl : one=zero ∨ one=one)
    have e := b w aw
    rw [hop_eq hp (show Per one p from rfl) ⟨aw,0,by rw [r0,r0];exact h⟩] at e
    rw [z1,←e];exact act w aw
  exact (all y py).mpr ((all x px).mp sx)

-- word version
noncomputable def jump (m p r : Nat) (x : W) : W := fun i =>
  if i%m=r%m then hop p (row m x (i%m)) (i/m) else x i

theorem jump_row' (hp : Prime p) (mp : 0<m) (px : Per x (m*p)) (r s) :
    row m (jump m p r x) s = if s%m=r%m then hop p (row m x s) else row m x s := by
  have a (j) : (s+m*j)%m=s%m := Nat.add_mul_mod_self_left _ _ _
  have b (j) : (s+m*j)/m=s/m+j := Nat.add_mul_div_left _ _ mp
  funext j
  by_cases h : s%m=r%m
  · rw [if_pos h,row_red x s,hop_rot hp (row_per px _)]
    simp only [row,jump,a,b,h,if_true,R]
  rw [if_neg h]
  simp only [row,jump,a,h,if_false]

theorem jump_row (mp : 0<m) (rm : r<m) (sm : s<m) :
    row m (jump m p r x) s=if s=r then hop p (row m x r) else row m x s := by
  have a (j) : (s+m*j)%m=s := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  have b (j) : (s+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt sm,Nat.zero_add]
  funext j
  by_cases h : s=r
  · subst s
    rw [if_pos rfl]
    simp only [row,jump,a,b,Nat.mod_eq_of_lt rm,if_true]
  rw [if_neg h]
  simp only [row,jump,a,Nat.mod_eq_of_lt rm,h,if_false]

theorem jump_per (hp : Prime p) (mp : 0<m) (px : Per x (m*p)) (r) :
    Per (jump m p r x) (m*p) := by
  apply per_of_rows mp
  intro s sm
  rw [jump_row' hp mp px]
  split
  · exact hop_per hp (row_per px s)
  exact row_per px s

theorem jump_rot (hp : Prime p) (mp : 0<m) (px : Per x (m*p)) (i r) :
    jump m p r (R x i)=R (jump m p (r+i) x) i := by
  apply word_ext mp
  intro s _
  rw [jump_row' hp mp (px.rot i),row_rot,row_rot,jump_row' hp mp px,Nat.add_comm r i]
  simp only [cancel_mod mp i s r]

theorem jump_edge (hp : Prime p) (mp : 0<m) (rm : r<m) (px : Per x (m*p)) (a : On m p x r) :
    Edge x (jump m p r x) (m*p) := by
  apply edge_of_row mp px (jump_per hp mp px r) rm
  · rw [jump_row mp rm rm,if_pos rfl]
    exact hop_edge hp a
  intro s sm ne
  rw [jump_row mp rm sm,if_neg ne]

theorem jump_turn (mp : 0<m) (rm : r<m) (sm : s<m) (ne : r≠s) :
    jump m p r (turn m p s x)=turn m p s (jump m p r x) := by
  apply word_ext mp
  intro t tm
  simp only [jump_row mp rm tm,turn_row mp sm tm,turn_row mp sm rm,jump_row mp rm sm,
    if_neg ne,if_neg ne.symm]
  by_cases a : t=r
  · subst t; simp only [if_true,if_neg ne]
  simp only [if_neg a]

theorem jump_jump (hp : Prime p) (mp : 0<m) (rm : r<m) (a : On m p x r)
    (b : On m p (jump m p r x) r) : jump m p r (jump m p r x)=x := by
  have h := b
  unfold On at h
  rw [jump_row mp rm rm,if_pos rfl] at h
  apply word_ext mp
  intro s sm
  rw [jump_row mp rm sm]
  by_cases e : s=r
  · rw [if_pos e,jump_row mp rm rm,if_pos rfl,hop_hop hp a h,e]
  rw [if_neg e,jump_row mp rm sm,if_neg e]

/-- Changing the starting word inside the face changes only untouched rows. -/
theorem jump_cell (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) (h : SameCell m p x y)
    (same : row m x r=row m y r) : SameCell m p (jump m p r x) (jump m p r y) := by
  refine ⟨jump_per hp mp h.1 r,jump_per hp mp h.2.1 r,fun s sm => ?_⟩
  rw [jump_row mp rm sm,jump_row mp rm sm]
  by_cases e : s=r
  · rw [if_pos e,if_pos e,same];exact .inl rfl
  rw [if_neg e,if_neg e];exact h.2.2 s sm
end RowCell

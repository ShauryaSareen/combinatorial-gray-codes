import Row.Prime

namespace RowPair
open DD
variable {p : Nat} {x y z : W}

def Active (p : Nat) (x : W) := Per x p ∧ ¬Constant x
def Pair (p : Nat) (x y : W) := (P x p=true ∧ Next p x y) ∨ (P y p=true ∧ Next p y x)

theorem flip_parity (e : Edge x y p) : P x p ≠ P y p := by
  obtain ⟨i,lt,ne,eq⟩ := e
  induction p with
  | zero => omega
  | succ p ih =>
    rw [P,P]
    by_cases k : i=p
    · subst i
      have h : EqP x y p := fun j jl => eq j (by omega) (by omega)
      rw [h.par]
      cases P y p <;> simp [ne]
    have r := ih (by omega) (fun j l => eq j (by omega))
    rw [eq p (by omega) (by omega)]
    cases y p <;> simp [r]

theorem has_neighbors (hp : 0<p) (a : Active p x) (s : Small x) :
    (∃ y, Next p y x) ∧ (∃ z, Next p x z) := by
  let f : W := fun _ => false
  let t : W := fun _ => true
  have lt : f ≺ x := by
    apply LeG.strict
    · intro l
      obtain ⟨_,e⟩ := nzAbove l
      contradiction
    intro e
    exact a.2 (by rw [←e]; intro; rfl)
  have gt : x ≺ t := by
    apply fbit _ rfl
    apply Bool.eq_false_iff.mpr
    intro e
    exact a.2 (fun i => (lead1 e (s i) : R x i 0=true) |>.trans e.symm |>
      fun z => by simpa [R] using z)
  obtain ⟨l,m,h,w⟩ := brgc hp
  have u := (m x).mpr ⟨a.1,s⟩
  have v := (m f).mpr ⟨rfl,fun _ => irr _⟩
  have r := (m t).mpr ⟨rfl,fun _ => irr _⟩
  obtain ⟨A,B,rfl⟩ := List.append_of_mem u
  rw [List.pairwise_append] at h
  constructor
  · by_cases ae : A=[]
    · subst A
      have e : f∈B := (List.mem_cons.mp (by simpa using v : f∈x::B)).resolve_left
        (by intro k;rw [k] at lt; exact irr _ lt)
      have l := List.pairwise_cons.mp h.2.1 |>.1 f e
      exact False.elim (lt.le ((rank_lt a.1 (show Per f p from rfl) hp).mp l))
    · have ex : ∃ L y, A=L++[y] := by
        cases ar : A.reverse with
        | nil => exact False.elim (ae (by simpa using congrArg List.reverse ar))
        | cons y L => exact ⟨L.reverse,y,by simpa using congrArg List.reverse ar⟩
      obtain ⟨L,y,rfl⟩ := ex
      exact ⟨y,w _ _ L B (by simp)⟩
  cases B with
  | nil =>
    have e : t∈A := (List.mem_append.mp r).resolve_right
      (by intro k;rw [List.mem_singleton] at k;rw [k] at gt;exact irr _ gt)
    have l := h.2.2 t e x (by simp)
    exact False.elim (gt.le ((rank_lt (show Per t p from rfl) a.1 hp).mp l))
  | cons z B => exact ⟨z,w _ _ A B rfl⟩

theorem const_parity (odd : p%2=1) (c : Constant x) : P x p=x 0 := by
  have h (i) : P x i = if i%2=1 then x 0 else false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [P,ih,c i]
      by_cases l : i%2=1
      · rw [if_pos l,if_neg (by omega),Bool.xor_self]
      rw [if_neg l,if_pos (by omega),Bool.false_xor]
  rw [h,if_pos odd]

theorem paired (hp : Prime p) (odd : p%2=1) (a : Active p x) (s : Small x) :
    ∃ y, Active p y ∧ Pair p x y := by
  have p1 := hp.1
  obtain ⟨⟨u,h⟩,⟨v,g⟩⟩ := has_neighbors (by omega) a s
  cases e : P x p with
  | true =>
    refine ⟨v,⟨g.py,?_⟩,.inl ⟨e,g⟩⟩
    intro c
    obtain ⟨i,w⟩ := nzAbove g.lt
    exact flip_parity (next_prime g hp) (by rw [const_parity odd c,←c i,w,e])
  | false =>
    have z := flip_parity (next_prime h hp)
    have l : P u p=true := by cases l : P u p with
      | false => exact False.elim (z (l.trans e.symm))
      | true => rfl
    refine ⟨u,⟨h.px,?_⟩,.inr ⟨l,h⟩⟩
    intro c
    have d := lead1 (show u 0=true from (const_parity odd c).symm.trans l) h.lt.le
    exact a.2 (fun i => by simpa [R,d] using lead1 d (s i))

theorem pair_unique (hp : Prime p) (h : Pair p x y) (g : Pair p x z) : y=z := by
  rcases h with ⟨a,u⟩|⟨a,u⟩ <;> rcases g with ⟨b,v⟩|⟨b,v⟩
  · exact LeG.antisym (
      fun c => u.gap z v.py v.sy v.lt c) (fun c => v.gap y u.py u.sy u.lt c)
  · exact False.elim (flip_parity (next_prime v hp) (b.trans a.symm))
  · exact False.elim (flip_parity (next_prime u hp) (a.trans b.symm))
  exact LeG.antisym (fun c => v.gap y u.px u.sx c u.lt)
    (fun c => u.gap z v.px v.sx c v.lt)

theorem active_rot (t : 0<p) (a : Active p x) (i) : Active p (R x i) := by
  refine ⟨a.1.rot i,?_⟩
  intro c
  apply a.2
  intro j
  have e := c (p-i%p+j)
  have u := c (p-i%p)
  have v := Nat.mod_lt i t
  rw [←a.1.red i] at e u
  simp only [R,←Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt v),a.1.atAdd] at e u
  exact e.trans (u.symm.trans (by simpa using a.1.atAdd 0))

theorem unique_min (hp : Prime p) (a : Active p x) {i j : Nat}
    (u : Small (R x i)) (v : Small (R x j)) : i%p=j%p := by
  have l := hp.1
  have pos : 0<p := by omega
  have il := Nat.mod_lt i pos
  have jl := Nat.mod_lt j pos
  rw [←a.1.red i] at u
  rw [←a.1.red j] at v
  have h := u (p-i%p+j%p)
  have g := v (p-j%p+i%p)
  rw [rr,←Nat.add_assoc,Nat.add_sub_of_le (by omega),a.1.add] at h g
  have e := h.antisym g
  have fix : Per x (i%p+(p-j%p)) := by
    rw [Per,←rr,e,rr,Nat.add_sub_of_le (by omega)]
    exact a.1
  obtain ⟨b,r⟩ := a.1.root pos
  rcases hp.2 b (r.dvd a.1) with b1|bp
  · subst b
    exact False.elim (a.2 (fun i => by simpa [Nat.mod_one] using (r.2.1.bit i).symm))
  subst b
  have dvd := r.dvd fix
  have e := Nat.mod_eq_zero_of_dvd dvd
  by_cases z : i%p<j%p
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

def Link (p : Nat) (x y : W) : Prop :=
  Active p x ∧ Active p y ∧ ∃ i, Pair p (R x i) (R y i)

theorem covers (hp : Prime p) (odd : p%2=1) (a : Active p x) : ∃ y, Link p x y := by
  have pos : 0<p := by have := hp.1;omega
  obtain ⟨i,u,g⟩ := leastRot a.1 pos
  obtain ⟨y,b,h⟩ := paired hp odd (active_rot pos a i) g
  refine ⟨R y (p-i),a,active_rot pos b _,i,?_⟩
  rw [rr,Nat.sub_add_cancel (by omega),show R y p=y from b.1]
  exact h

theorem unique (hp : Prime p) (h : Link p x y) (g : Link p x z) : y=z := by
  obtain ⟨a,b,i,u⟩ := h
  obtain ⟨_,c,j,v⟩ := g
  have eq := unique_min hp a (i:=i) (j:=j)
    (u.elim (fun l => l.2.sx) (fun l => l.2.sy))
    (v.elim (fun l => l.2.sx) (fun l => l.2.sy))
  rw [←a.1.red i,←b.1.red i,eq] at u
  rw [←a.1.red j,←c.1.red j] at v
  have e := congrArg (fun w => R w (p-j%p)) (pair_unique hp u v)
  have l := hp.1
  have t := Nat.mod_lt j (by omega : 0<p)
  simp only [rr,Nat.add_sub_of_le (Nat.le_of_lt t),show R y p=y from b.1,
    show R z p=z from c.1] at e
  exact e

theorem equivariant (hp : Prime p) (h : Link p x y) (k) : Link p (R x k) (R y k) := by
  obtain ⟨a,b,i,u⟩ := h
  have pos : 0<p := by have := hp.1;omega
  refine ⟨active_rot pos a _,active_rot pos b _,p-k%p+i,?_⟩
  have t := Nat.mod_lt k pos
  rw [←a.1.red k,←b.1.red k,rr,rr,←Nat.add_assoc,Nat.add_sub_of_le (by omega),
    a.1.add,b.1.add]
  exact u

theorem edge (hp : Prime p) (h : Link p x y) : Edge x y p := by
  obtain ⟨a,b,i,u⟩ := h
  have e : Edge (R x i) (R y i) p := by
    rcases u with e|e
    · exact next_prime e.2 hp
    obtain ⟨k,l,n,t⟩ := next_prime e.2 hp
    exact ⟨k,l,n.symm,fun j hj z => (t j hj z).symm⟩
  obtain ⟨k,l,n,t⟩ := e
  have pos : 0<p := by omega
  refine ⟨(i+k)%p,Nat.mod_lt _ pos,by rw [a.1.bit,b.1.bit];exact n,?_⟩
  intro j jl ne
  let r := (p-i%p+j)%p
  have q : (i+r)%p=j := by
    unfold r
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,←Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ pos)),Nat.add_mod_left,Nat.mod_eq_of_lt jl]
  have g := t r (Nat.mod_lt _ pos) (fun e => ne (by rw [e] at q; exact q.symm))
  rw [←q,a.1.bit,b.1.bit]
  exact g

theorem matching (hp : Prime p) (odd : p%2=1) :
    (∀ x, Active p x → ∃ y, Link p x y ∧ ∀ z, Link p x z → y=z) ∧
    (∀ x y, Link p x y → Link p y x ∧ Edge x y p ∧ ∀ i, Link p (R x i) (R y i)) := by
  constructor
  · intro x a
    obtain ⟨y,h⟩ := covers hp odd a
    exact ⟨y,h,fun _ => unique hp h⟩
  intro x y h
  refine ⟨?_,edge hp h,equivariant hp h⟩
  obtain ⟨a,b,i,e⟩ := h
  exact ⟨b,a,i,e.symm⟩

end RowPair
#print axioms RowPair.matching

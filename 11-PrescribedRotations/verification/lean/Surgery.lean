import Separation
namespace DD
variable {V : Type} {E : V → V → Prop} {a b c d e f u v : V} {l m p q : List V}

/-- Inclusive endpoints. Singletons allow consecutive cuts. -/
inductive Route (E : V → V → Prop) : V → List V → V → Prop where
| one (x) : Route E x [x] x
| join {x y z t l m} : Route E x l y → E y z → Route E z m t → Route E x (l++m) t

theorem Route.rev (s : ∀ x y, E x y → E y x) (r : Route E a l b) : Route E b l.reverse a := by
  induction r with
  | one => exact .one _
  | join _ w _ il ir => rw [List.reverse_append]; exact ir.join (s _ _ w) il

theorem Route.cons (r : Route E a l b) : ∃ t, l = a :: t := by
  induction r with
  | one => exact ⟨[],rfl⟩
  | join _ _ _ il _ => obtain ⟨t,rfl⟩ := il;exact ⟨_,rfl⟩

theorem Route.walk (r : Route E a l b) : Walk E l := by
  induction r with
  | one =>
    intro x y u v h
    have := congrArg List.length h;simp at this;omega
  | @join a b c d l m left h right il ir =>
    intro x y u v eq
    rcases List.append_eq_append_iff.mp eq with ⟨t,_,e⟩ | ⟨t,g,f⟩
    · exact ir x y t v e
    cases t with
    | nil => exact ir x y [] v (by simpa using f.symm)
    | cons z t =>
      simp only [List.cons_append,List.cons.injEq] at f
      obtain ⟨rfl,k⟩ := f
      cases t with
      | cons w t =>
        simp only [List.cons_append,List.cons.injEq] at k
        obtain ⟨rfl,_⟩ := k
        exact il _ _ u t g
      | nil =>
        have last : ∀ {α β : V} {w}, Route E α w β → ∃ t, w=t++[β] := by
          intro α β w r
          induction r with
          | one => exact ⟨[],rfl⟩
          | join _ _ _ _ i => obtain ⟨t,rfl⟩ := i;exact ⟨_,by rw [←List.append_assoc]⟩
        obtain ⟨z,lz⟩ := last left
        obtain ⟨t,mt⟩ := right.cons
        have t1 := congrArg List.reverse (g.symm.trans lz)
        simp at t1
        simp [mt] at k
        rw [t1.1,k.1];exact h

/-- The repair at exponent three transports the U1 ... V2 segment backwards. -/
theorem repairThree (s : ∀ x y, E x y → E y x)
    (left : Route E a l u) (middle : Route E v m b)
    (part : Route E c p d) (right : Route E e q f)
    (ad : E u d) (cv : E c v) (be : E b e) :
    Route E a (l++p.reverse++m++q) f ∧
    (l++p.reverse++m++q).Perm (l++m++p++q) := by
  refine ⟨((left.join ad (part.rev s)).join cv middle).join be right,?_⟩
  apply List.Perm.append_right
  rw [List.append_assoc,List.append_assoc]
  exact List.Perm.append_left _ (((List.reverse_perm (l:=p)).append_right m).trans
    List.perm_append_comm)

/-- Pósa closure, with pivots already ordered along the path.
Suffices for any length and any number of suffix reversals. A node specifies a
pivot b and untouched earlier pivots in l. Its new end is the old successor c. -/
inductive Close (E : V → V → Prop) : V → List V → V → Prop where
| done {a l b} : Route E a l b → E b a → Close E a l b
| step {a b c d l m} : Route E a l b → E b c → Route E c m d →
    E b d → Close E a (l++m.reverse) c → Close E a (l++m) d

theorem Close.cycle (z : Close E a l b) (nd : l.Nodup) :
    ∃ t d, t.Perm l ∧ t.Nodup ∧ Walk E (t++[a]) ∧ Route E a t d ∧ E d a := by
  induction z with
  | @done l b r h => exact ⟨l,b,.refl _,nd,(r.join h (.one _)).walk,r,h⟩
  | @step b c d l m _ _ _ _ _ ih =>
    have p : (l++m.reverse).Perm (l++m) := List.Perm.append_left _ (List.reverse_perm m)
    obtain ⟨t,v,g,h,w,r,e⟩ := ih (p.nodup_iff.mpr nd)
    exact ⟨t,v,g.trans p,h,w,r,e⟩

/-- Prefix form. A sequence of pivots is certified before doing any rotation.
The first argument after the list is its end and the second the next end to use.
The external tail can be any route joined by the supplied edge. -/
inductive Pivots (E : V → V → Prop) (start : V) : List V → V → V → Prop where
| terminal {l b t} : Route E start l b → E t start → Pivots E start l b t
| more {l m b c d t} : E b c → Route E c m d → E b t →
    Pivots E start l b c → Pivots E start (l++m) d t

theorem Pivots.closes (s : ∀ x y, E x y → E y x)
    (z : Pivots E a l b d) (r : Route E c m d) (g : E b c) :
    Close E a (l++m) d := by
  have aux : ∀ {l b t}, Pivots E a l b t → Route E a l b := by
    intro p f t z
    induction z with
    | terminal h _ => exact h
    | more h r _ _ ih => exact ih.join h r
  induction z generalizing m c with
  | terminal p e => exact .done (p.join g r) e
  | more h p e z ih =>
    rw [List.append_assoc]
    have k := p.join g r
    exact .step (aux z) h k e (ih (k.rev s) e)

/-- Middle of the exponent k≥5 template, after the paired edges have been
deleted. Base chunks are U1...U0, V0...V2. An outer level wraps it with
U(2i+1)...V(2i-1) on the left and U(2i)...V(2i+2) on the right. -/
inductive Ladder (E : V → V → Prop) : V → List V → V → Prop where
| base {l m x u v w} : Route E x l u → E x v → Route E v m w →
    Ladder E u (l++m) w
| wrap {l m p u b c d e f} : Ladder E u m b → Route E c l d → Route E e p f →
    E b c → E d e → Ladder E u (l++m++p) f

theorem Ladder.reorder (s : ∀ x y, E x y → E y x) (h : Ladder E a l b) :
    ∃ m, m.Perm l ∧ Route E a m b := by
  induction h with
  | base r e t => exact ⟨_,(List.reverse_perm _).append_right _,(r.rev s).join e t⟩
  | wrap _ r t e g ih =>
    obtain ⟨m,p,u⟩ := ih
    exact ⟨_,((p.append_right _).trans List.perm_append_comm).append_right _,
      (u.join e r).join g t⟩

/-- All higher odd exponents. The new order is the initial part, the terminal
interval, the reordered ladder, then the final part. -/
theorem repairLarge (s : ∀ x y, E x y → E y x)
    (left : Route E a l b) (mid : Ladder E c m d)
    (part : Route E e p f) (right : Route E u q v)
    (be : E b e) (fc : E f c) (du : E d u) :
    ∃ t, t.Perm (l++m++p++q) ∧ Route E a t v := by
  obtain ⟨w,g,h⟩ := mid.reorder s
  refine ⟨l++p++w++q,?_,((left.join be part).join fc h).join du right⟩
  apply List.Perm.append_right
  rw [List.append_assoc,List.append_assoc]
  exact List.Perm.append_left _ ((g.append_left _).trans List.perm_append_comm)

/-- Two opened cycles can be spliced, provided the corresponding opposite
edges exist. Each cycle may first be rooted at either end of its opened edge. -/
theorem mergeCycles (s : ∀ x y, E x y → E y x)
    (r : Route E a l b) (t : Route E c m d) (ac : E a c) (bd : E b d)
    (nd : (l++m).Nodup) :
    ∃ w, w.Perm (l++m) ∧ w.Nodup ∧ Walk E (w++[a]) := by
  have p : (l++m.reverse).Perm (l++m) := (List.reverse_perm m).append_left l
  exact ⟨_,p,p.nodup_iff.mpr nd,((r.join bd (t.rev s)).join (s _ _ ac) (.one _)).walk⟩
end DD

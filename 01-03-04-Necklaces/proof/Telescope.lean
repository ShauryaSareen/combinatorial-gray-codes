import BoardData
/-! Generic incidence algebra. Nothing here mentions words of a particular length. -/
open DD Flux
namespace Board4
section
variable {V α : Type}
open Classical

/-- number of incidences of `v` in an arc list, either end -/
noncomputable def inc (v : V) (F : List (Arc V)) : Nat :=
  (F.map Prod.fst).count v + (F.map Prod.snd).count v
noncomputable def one (v u : V) : Nat := if u = v then 1 else 0

@[simp] theorem inc_nil (v : V) : inc v [] = 0 := by simp [inc]
@[simp] theorem inc_cons (v : V) (e : Arc V) (F) : inc v (e::F) = one v e.1 + one v e.2 + inc v F := by
  simp only [inc,List.map_cons,List.count_cons,one,beq_iff_eq]; omega
theorem perm_of_mem {A B : List V} (a : A.Nodup) (b : B.Nodup) (h : ∀ x, x∈A ↔ x∈B) : A.Perm B := by
  rw [List.perm_iff_count]; intro x; rw [a.count,b.count]; simp [h]
theorem inc_append (v : V) (F G : List (Arc V)) : inc v (F++G) = inc v F + inc v G := by
  simp only [inc,List.map_append,List.count_append]; omega
theorem inc_perm (v : V) {F G : List (Arc V)} (h : F.Perm G) : inc v F = inc v G := by
  unfold inc; rw [(h.map Prod.fst).count_eq,(h.map Prod.snd).count_eq]
theorem count_one (v a : V) (l : List V) : (a::l).count v = one v a + l.count v := by
  simp only [List.count_cons,one,beq_iff_eq]; omega

/-- **Incidence cancellation.** For a chain with source `s`, sink `t` and cut steps `l`, additions exceed
cuts by exactly one incidence at the source and one at the sink. Every internal word cancels, whatever
coincidences there are between words. -/
theorem telescope (f : Z → V) (v : V) : ∀ (l : List (Z×Z)) (s t : Z),
    inc v ((adds s t l).map fun e => (f e.1,f e.2)) =
      inc v (l.map fun e => (f e.1,f e.2)) + one v (f s) + one v (f t)
  | [], s, t => by simp [adds]; omega
  | e::l, s, t => by
    rw [adds,List.map_cons,inc_cons,telescope f v l e.2 t,List.map_cons,inc_cons]
    simp only; omega

/-- the same, summed over any list of chains -/
theorem telescopes (f : Z → V) (v : V) (C : List Chain) :
    inc v ((C.flatMap Chain.adds).map fun e => (f e.1,f e.2)) =
      inc v ((C.flatMap Chain.cuts).map fun e => (f e.1,f e.2)) +
        ((C.map fun c => f c.src) ++ (C.map fun c => f c.sink)).count v := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.flatMap_cons,List.map_append,inc_append,List.map_cons,List.count_append,count_one] at ih ⊢
    rw [ih,Chain.adds,telescope]; simp only [Chain.cuts]; omega

/-! ### Path pairs -/
theorem mem_pairs {l : List V} {x y : V} : (x,y) ∈ pairs l ↔ DD.Link x y l := by
  induction l with
  | nil => simp [pairs,DD.Link]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [pairs,List.not_mem_nil,false_iff]
      rintro ⟨u,v,e⟩
      have := congrArg List.length e; simp at this; omega
    | cons b l =>
      rw [pairs,List.mem_cons,ih]
      constructor
      · rintro (e|⟨u,v,e⟩)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact ⟨[],l,rfl⟩
        exact ⟨a::u,v,by rw [e]; rfl⟩
      · rintro ⟨u,v,e⟩
        cases u with
        | nil => simp at e; exact .inl (by rw [e.1,e.2.1])
        | cons c u => simp at e; exact .inr ⟨u,v,by rw [e.2]⟩

theorem inc_pairs (v : V) : ∀ (a : V) (l : List V),
    inc v (pairs (a::l)) + one v a + one v ((a::l).getLast (by simp)) = 2*(a::l).count v
  | a, [] => by simp [pairs,one]; split <;> simp_all
  | a, b::l => by
    have := inc_pairs v b l
    rw [pairs,inc_cons,count_one]
    rw [List.getLast_cons (by simp)]
    simp only; omega

theorem link_unique_right {l : List V} (nd : l.Nodup) {x y z : V} (a : DD.Link x y l) (b : DD.Link x z l) : y = z := by
  obtain ⟨u,v,rfl⟩ := a
  obtain ⟨p,q,e⟩ := b
  have : ∀ (u p v q : List V), (u++x::y::v).Nodup → u++x::y::v = p++x::z::q → y = z := by
    intro u
    induction u with
    | nil =>
      intro p v q nd e
      cases p with
      | nil => simp at e; exact e.1
      | cons c p =>
        simp at e; obtain ⟨rfl,e⟩ := e
        have : x ∈ y::v := by rw [e]; simp
        exact absurd this (List.nodup_cons.mp nd).1
    | cons c u ih =>
      intro p v q nd e
      cases p with
      | nil =>
        simp at e; obtain ⟨rfl,e⟩ := e
        exact absurd (by simp) (List.nodup_cons.mp nd).1
      | cons d p => simp at e; exact ih p v q (List.nodup_cons.mp nd).2 e.2
  exact this u p v q nd e

theorem link_reverse {l : List V} {x y : V} (a : DD.Link x y l) : DD.Link y x l.reverse := by
  obtain ⟨u,v,rfl⟩ := a; exact ⟨v.reverse,u.reverse,by simp⟩
theorem link_unique_left {l : List V} (nd : l.Nodup) {x y z : V} (a : DD.Link y x l) (b : DD.Link z x l) : y = z :=
  link_unique_right ((List.reverse_perm l).nodup_iff.mpr nd) (link_reverse a) (link_reverse b)
theorem link_asymm {l : List V} (nd : l.Nodup) {x y : V} (a : DD.Link x y l) (b : DD.Link y x l) : False := by
  obtain ⟨u,v,rfl⟩ := a
  obtain ⟨nu,nv,_⟩ := List.nodup_append.mp nd
  have h1 := (List.nodup_cons.mp nv)
  rcases splitLink b with c|c|⟨⟨_,e⟩,_⟩
  · obtain ⟨p,q,rfl⟩ := c
    exact (List.nodup_append.mp nd).2.2 x (by simp) x (by simp) rfl
  · obtain ⟨p,q,e⟩ := c
    cases p with
    | nil => simp at e; exact h1.1 (by rw [e.1]; simp)
    | cons c p =>
      simp at e
      apply h1.1; rw [e.2]; simp
  · exact (List.nodup_append.mp nd).2.2 y (by rw [e]; simp) y (by simp) rfl
theorem link_ne {l : List V} (nd : l.Nodup) {x y : V} (a : DD.Link x y l) : x ≠ y := by
  rintro rfl; exact link_asymm nd a a

theorem Near.symm {P : List V} {u v : V} (h : Near P u v) : Near P v u := Or.symm h
theorem Near.left {P : List V} {u v : V} (h : Near P u v) : u ∈ P := by
  rcases h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩ <;> simp
theorem Near.right {P : List V} {u v : V} (h : Near P u v) : v ∈ P := h.symm.left

/-- a list entry has at most two neighbours -/
theorem near_two {P : List V} (nd : P.Nodup) {o u v z : V} (hu : Near P o u) (hv : Near P o v) (ne : u ≠ v)
    (hz : Near P o z) : z = u ∨ z = v := by
  rcases hu with a|a <;> rcases hv with b|b <;> rcases hz with c|c
  · exact absurd (link_unique_right nd a b) ne
  · exact absurd (link_unique_right nd a b) ne
  · exact .inl (link_unique_right nd c a)
  · exact .inr (link_unique_left nd c b)
  · exact .inr (link_unique_right nd c b)
  · exact .inl (link_unique_left nd c a)
  · exact absurd (link_unique_left nd a b) ne
  · exact absurd (link_unique_left nd a b) ne

theorem nodup_pairs : ∀ {l : List V}, l.Nodup → (pairs l).Nodup
  | [], _ => by simp [pairs]
  | [_], _ => by simp [pairs]
  | a::b::l, nd => by
    rw [pairs,List.nodup_cons]
    refine ⟨fun h => ?_,nodup_pairs (List.nodup_cons.mp nd).2⟩
    obtain ⟨u,v,e⟩ := mem_pairs.mp h
    exact (List.nodup_cons.mp nd).1 (by rw [e]; simp)

/-- any way of turning the edges keeps them distinct -/
theorem nodup_turn {l : List V} (nd : l.Nodup) (g : V×V → V×V) (q : V×V → Bool)
    (hg : ∀ e, g e = e ∨ g e = (e.2,e.1)) : (((pairs l).filter q).map g).Nodup := by
  have h := (nodup_pairs nd).filter q
  rw [List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ h
  rintro ⟨a,b⟩ ⟨c,d⟩ m k ne e
  have m := mem_pairs.mp (List.mem_filter.mp m).1
  have k := mem_pairs.mp (List.mem_filter.mp k).1
  rcases hg (a,b) with x|x <;> rcases hg (c,d) with y|y <;> rw [x,y] at e
  · exact ne e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact link_asymm nd m k
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact link_asymm nd m k
  · obtain ⟨h1,h2⟩ := Prod.mk.inj e; simp at h1 h2; exact ne (by rw [h1,h2])

theorem inc_turn (v : V) (g : V×V → V×V) (hg : ∀ e, g e = e ∨ g e = (e.2,e.1)) (F : List (V×V)) :
    inc v (F.map g) = inc v F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    rw [List.map_cons,inc_cons,inc_cons,ih]
    rcases hg e with h|h <;> rw [h]
    simp only; omega

theorem inc_filter (v : V) (q : V×V → Bool) (F : List (V×V)) :
    inc v F = inc v (F.filter q) + inc v (F.filter fun e => !q e) := by
  rw [←inc_append]; exact inc_perm v (List.filter_append_perm q F).symm

theorem inc_zero {v : V} {F : List (V×V)} (h : ∀ e∈F, e.1≠v ∧ e.2≠v) : inc v F = 0 := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    have := h e (by simp)
    rw [inc_cons,ih (fun x m => h x (List.mem_cons_of_mem _ m))]; simp [one,this]
end
end Board4

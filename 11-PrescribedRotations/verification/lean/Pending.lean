import Bands
namespace DD
variable {α : Type} {x y : α} {l s m t r p q : List α} {keep : α → Bool}
def Link (x y : α) (l : List α) : Prop := ∃ a b, l=a++x::y::b

theorem Link.left (h : Link x y l) (m : List α) : Link x y (l++m) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b++m,by simp⟩
theorem Link.right (h : Link x y m) (l : List α) : Link x y (l++m) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨l++a,b,by simp⟩

theorem splitLink (h : Link x y (l++m)) :
    Link x y l ∨ Link x y m ∨ (∃ a, l=a++[x]) ∧ (∃ b, m=y::b) := by
  obtain ⟨a,b,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨u,_,g⟩|⟨u,f,g⟩
  · exact Or.inr (Or.inl ⟨u,b,g⟩)
  cases u with
  | nil => exact Or.inr (Or.inl ⟨[],b,by simpa using g.symm⟩)
  | cons u us =>
    simp only [List.cons_append,List.cons.injEq] at g
    cases us with
    | nil =>
      exact Or.inr (Or.inr ⟨⟨a,by rw [f,g.1]⟩,⟨b,by simpa using g.2.symm⟩⟩)
    | cons v vs =>
      simp only [List.cons_append,List.cons.injEq] at g
      exact Or.inl ⟨a,vs,by rw [f,g.1,g.2.1]⟩

theorem avoid (h : Link x y (l++s++m)) (non : s≠[]) (clearS : s.filter keep=[])
    (a : keep x=true) (b : keep y=true) : Link x y l ∨ Link x y m := by
  have nox : x ∉ s := fun e => by
    have f := List.mem_filter.mpr ⟨e,a⟩;rw [clearS] at f;contradiction
  have noy : y ∉ s := fun e => by
    have f := List.mem_filter.mpr ⟨e,b⟩;rw [clearS] at f;contradiction
  rcases splitLink h with e|e|⟨⟨a,f⟩,_⟩
  · rcases splitLink e with q|⟨u,v,g⟩|⟨_,⟨v,g⟩⟩
    · exact Or.inl q
    · exact False.elim (nox (by simp [g]))
    · exact False.elim (noy (by simp [g]))
  · exact Or.inr e
  have r := congrArg List.reverse f
  rw [List.reverse_append,List.reverse_append] at r
  cases h : s.reverse with
  | nil => simp at h;contradiction
  | cons z zs =>
    rw [h] at r
    simp at r
    apply False.elim;apply nox
    rw [← List.mem_reverse,h];simp [r.1]

def Preserves (keep : α → Bool) (l r : List α) : Prop :=
  l.filter keep = r.filter keep ∧
  ∀ x y, keep x=true → keep y=true → Link x y l → Link x y r

/-- Replacing two disjoint nonempty intervals and retaining the intervening
list in its original direction preserves order and all marked adjacencies. -/
theorem outsideInvariant (hs : s≠[]) (ht : t≠[]) (cs : s.filter keep=[])
    (ct : t.filter keep=[]) (cp : p.filter keep=[]) (cq : q.filter keep=[])
    (l m r : List α) : Preserves keep (l++s++m++t++r) (l++p++m++q++r) := by
  refine ⟨by simp [cs,ct,cp,cq],?_⟩
  intro x y a b h
  rcases avoid h ht ct a b with H|H
  · rcases avoid H hs cs a b with G|G
    · exact (((G.left p).left m).left q).left r
    exact ((G.right (l++p)).left q).left r
  exact H.right _

theorem Preserves.chain (A : Preserves keep l m) (B : Preserves keep m r) :
    Preserves keep l r :=
  ⟨A.1.trans B.1,fun a b x y h => B.2 a b x y (A.2 a b x y h)⟩

theorem Preserves.restrict {f : α → Bool} (a : Preserves keep l m)
    (sub : ∀ z, f z=true → keep z=true) : Preserves f l m := by
  have F : ∀ t : List α, (t.filter keep).filter f=t.filter f := by
    intro t
    induction t with
    | nil => rfl
    | cons x t ih =>
      have u := sub x
      cases h : keep x <;> cases g : f x <;> simp [h,g,ih] at *
  exact ⟨(F l).symm.trans ((congrArg (List.filter f) a.1).trans (F m)),
    fun x y p q => a.2 x y (sub x p) (sub y q)⟩
end DD

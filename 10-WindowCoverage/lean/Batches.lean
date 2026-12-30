import Rectangle
namespace Line

variable {q B width m n : Nat} {p r : Pred} {x y z : W}

theorem Walk.join (a : Walk x y m p) (b : Walk y z n r) :
    Walk x z (m+n-1) (fun u => p u ∨ r u) := by
  induction b generalizing x m p with
  | one w =>
    rw [Nat.add_sub_cancel]
    apply a.exactly
    intro u
    exact ⟨fun h => .inl h,fun h => h.elim id (fun e => e.symm ▸ a.info.2.2.1)⟩
  | @glue y s t z n i f g b e c ih _ =>
    have := b.info.1
    have := a.info.1
    rw [show m+(n+i)-1=m+n-1+i by omega]
    exact ((ih a).glue e c).exactly (by simp [or_assoc])

theorem Walk.suffix (t : Walk x y m p) (s : W) :
    Walk (x++s) (y++s) m (fun u => ∃ v, p v ∧ u=v++s) := by
  induction t with
  | one x => exact (Walk.one _).exactly (by simp)
  | glue a e b ih jh =>
    obtain ⟨l,r,c,d,h,rfl,rfl⟩ := e
    apply (ih.glue (by exact ⟨l,r++s,c,d,h,by simp,by simp⟩) jh).exactly
    simp [or_and_right,exists_or]

theorem Walk.prefix (t : Walk x y m p) (s : W) :
    Walk (s++x) (s++y) m (fun u => ∃ v, p v ∧ u=s++v) := by
  induction s with
  | nil => simpa
  | cons c s ih =>
    apply (ih.cons c).exactly
    intro u
    constructor
    · rintro ⟨l,⟨v,e,rfl⟩,rfl⟩
      exact ⟨v,e,rfl⟩
    · rintro ⟨v,e,rfl⟩
      exact ⟨s++v,⟨v,e,rfl⟩,rfl⟩

def Legal (q B : Nat) (x : W) := valid q x ∧ wt x ≤ B
theorem legalBlank (hq : 0 < q) (B n : Nat) : Legal q B (Z n) :=
  ⟨valid_Z hq _,by simp [wt,Z,List.countP_replicate]⟩

theorem wt_add (x y : W) : wt (x++y) = wt x + wt y := List.countP_append

theorem write (hq : 0 < q) (ok : Legal q B x) :
    ∃ n p, Walk (Z x.length) x n p ∧ n ≤ x.length+1 ∧ ∀ u, p u → Legal q B u := by
  induction x with
  | nil => exact ⟨_,_,Walk.one [],by simp,by simpa⟩
  | cons a x ih =>
    have tail : Legal q B x := by
      refine ⟨((valid_cons _ _ _).mp ok.1).2,?_⟩
      have := ok.2
      simp only [wt,List.countP_cons] at *
      omega
    obtain ⟨n,p,t,e,g⟩ := ih tail
    have v := t.cons 0
    have o (u : W) (h : ∃ w, p w ∧ u=0::w) : Legal q B u := by
      obtain ⟨w,pw,rfl⟩ := h
      have r := g w pw
      exact ⟨by simp [hq,r.1],by simpa [wt] using r.2⟩
    cases a with
    | zero => exact ⟨_,_,v,by simp;omega,o⟩
    | succ a =>
      have d : Adj (0::x) (a.succ::x) := ⟨[],x,0,a.succ,by omega,rfl,rfl⟩
      refine ⟨_,_,v.glue d (Walk.one _),by simp;omega,?_⟩
      rintro u (h|rfl)
      · exact o _ h
      · exact ok

def Batch (q width B M : Nat) (p : Pred) :=
  ∃ n v, Walk (Z width) (Z width) n v ∧ n ≤ M+1 ∧ (∀ x, v x → Legal q B x) ∧
    ∀ w, p w → ∃ x, v x ∧ Reads x w

theorem Batch.stay (hq : 0 < q) (width B m : Nat) (e : ∀ w, ¬p w) :
    Batch q width B m p :=
  ⟨_,_,Walk.one _,by omega,by rintro x rfl; exact legalBlank hq B width,
    fun w h => (e w h).elim⟩

theorem Batch.weaken (t : Batch q width B m p) (le : m ≤ n) (s : ∀ w, r w → p w) :
    Batch q width B n r := by
  obtain ⟨i,v,a,b,c,d⟩ := t
  exact ⟨i,v,a,by omega,c,fun w h => d _ (s w h)⟩

theorem Batch.join (a : Batch q width B m p) (b : Batch q width B n r) :
    Batch q width B (m+n) (fun w => p w ∨ r w) := by
  obtain ⟨i,v,t,e,g,h⟩ := a
  obtain ⟨j,u,s,f,k,l⟩ := b
  refine ⟨_,_,t.join s,by omega,fun x hx => hx.elim (g x) (k x),?_⟩
  rintro w (hw|hw)
  · obtain ⟨x,bx,rw⟩ := h _ hw
    exact ⟨x,.inl bx,rw⟩
  · obtain ⟨x,bx,rw⟩ := l _ hw
    exact ⟨x,.inr bx,rw⟩

theorem Batch.scan (hq : 0 < q) (t : Walk x y m p) (len : x.length=width)
    (ok : ∀ v, p v → Legal q B v) :
    Batch q width B (m+2*width) (fun w => ∃ v, p v ∧ Reads v w) := by
  have a := t.info
  have e := a.2.2.2.1 _ a.2.2.1
  obtain ⟨l,u,left,c,f⟩ := write hq (ok _ a.2.1)
  obtain ⟨j,v,right,d,g⟩ := write hq (ok _ a.2.2.1)
  rw [e,len] at right
  rw [len] at left
  refine ⟨_,_,(left.join t).join right.rev,by omega,?_,?_⟩
  · rintro z ((h|h)|h)
    · exact f _ h
    · exact ok _ h
    · exact g _ h
  · rintro w ⟨z,h,r⟩
    exact ⟨z,.inl (.inr h),r⟩

theorem Batch.each {α : Type} (hq : 0 < q) (L : List α) (P : α → Pred)
    (cost : α → Nat) (batch : ∀ a ∈ L, Batch q width B (cost a) (P a)) :
    Batch q width B (L.map cost).sum (fun w => ∃ a ∈ L, P a w) := by
  induction L with
  | nil => exact Batch.stay hq _ _ _ (by simp)
  | cons a L ih =>
    have u := batch a (by simp)
    have v := ih (fun b hb => batch b (.tail _ hb))
    exact (u.join v).weaken (Nat.le_refl _) (by simp)

theorem Batch.obtainWalk (t : Batch q width B m (words q n)) :
    ∃ e, Covers q n width B e ∧ e ≤ m := by
  obtain ⟨i,v,a,b,c,d⟩ := t
  have e := a.info.1
  refine ⟨i-1,⟨Z width,v,?_,c,fun w l h => d w ⟨l,h⟩⟩,by omega⟩
  rw [Nat.sub_add_cancel e]
  exact a
end Line

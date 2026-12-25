import OddCube
namespace Eight
open DD
variable {A : Type} {E : A → A → Prop} {P : A → Prop} {x y : A}

theorem Span.layer (s : Span E P x y) (b : Bool) :
    Span (BitStep E) (fun t => t.1=b ∧ P t.2) (b,x) (b,y) := by
  apply (s.image (F:=BitStep E) (b,·) (by simp)
      (fun _ _ h => .inr ⟨rfl,h⟩)).as
  rintro ⟨c,a⟩;simp;exact and_comm

theorem Span.twice (s : Span E P x y) (sym : ∀ i j, E i j → E j i) (b : Bool) :
    Span (BitStep E) (fun z => P z.2) (b,x) (!b,x) := by
  apply ((s.layer b).add (u:=(!b,y)) (.inl ⟨by simp,rfl⟩) ((s.rev sym).layer (!b))
    (by rintro ⟨a,u⟩ ⟨rfl,_⟩ ⟨h,_⟩;simp at h)).as
  rintro ⟨d,t⟩;cases b <;> cases d <;> simp

structure Paths (q : Cube) : Prop where
  anti : Span q.step (fun _ => True) q.zero q.ones
  half : ∃ z, Span q.step (fun x => q.mid x=false) q.zero z
  ordinary : Span q.step q.ordinary q.zero q.ones
  both : ∃ a b, Span q.step q.both a b

theorem extend {q : Cube} (g : Good q) (h : Paths q) : Paths (grow q) := by
  obtain ⟨z,w⟩ := h.half
  constructor
  · have a := h.anti.double q.colour g.change
    rw [g.start,g.finish] at a
    have b := (h.anti.rev g.symm).twice g.symm false
    apply ((a.layer false).add (u:=(true,false,q.ones)) (.inl ⟨by simp,rfl⟩) (b.layer true)
      (by rintro ⟨i,t⟩ j k; simp_all)).as
    rintro ⟨i,j,x⟩;cases i <;> simp
  · exact ⟨_,(w.twice g.symm false).twice (symBit g.symm) false⟩
  · have a := (h.ordinary.layer false).layer false
    have b := ((h.anti.rev g.symm).layer true).layer false
    have c := (h.ordinary.layer true).layer true
    have ab := a.add (u:=(false,true,q.ones)) (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩) b (by
      rintro ⟨i,j,x⟩ h k;simp_all)
    apply (ab.add (u:=(true,true,q.zero)) (.inl ⟨by simp,rfl⟩) c (by rintro ⟨i,j,x⟩ h k;cases i <;> simp_all)).as
    rintro ⟨i,j,x⟩;cases i <;> cases j <;> simp [grow]
  · have a := ((h.ordinary.rev g.symm).layer false).layer false
    have b := (w.layer true).layer false
    refine ⟨_,_,(a.add (u:=(false,true,q.zero)) (.inr ⟨rfl,.inl ⟨by simp,rfl⟩⟩) b ?_).as ?_⟩
    · rintro ⟨i,j,x⟩ h k;simp_all
    rintro ⟨i,j,x⟩;cases i <;> cases j <;> simp [grow]

theorem paths (k : Nat) : Paths (cube k) := by
  induction k with
  | succ k ih => exact extend (good k) ih
  | zero =>
    have p : Span (fun x y : Bool => x≠y) (fun _ => True) false true := by
      apply ((Span.pt false).add (u:=true) (by decide) (.pt true) (by simp)).as
      intro x;cases x <;> simp
    exact ⟨p,⟨_,.pt _⟩,p,⟨_,_,.pt false⟩⟩

def Code (q : Cube) (l : List q.W) :=
  l.Nodup ∧ Walk q.step l ∧ Transversal (fun x => x ∈ l) (RC q)

theorem oddNeckties (k : Nat) : ∃ l, Code (cube k) l := by
  obtain ⟨_,_,s⟩ := (paths k).both
  obtain ⟨l,d,p,r⟩ := s.list
  refine ⟨l,d,r.walk,?_⟩
  have e : (fun x => x∈l) = (cube k).both := funext fun a => propext (p a)
  rw [e]
  exact (good k).full
end Eight

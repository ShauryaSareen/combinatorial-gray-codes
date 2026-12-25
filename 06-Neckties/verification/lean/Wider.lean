import Square
namespace Literal
open DD Eight Eight.Halves

def wide (q : Cube) : Cube := {fix q with step := short (BitStep q.step)}
variable {q : Cube} {D : Nat}

theorem wideNeg (h : Negates q) : Negates (wide q) := by
  constructor
  · rintro ⟨b,x⟩;simp [wide,fix,h.inv]
  · rintro x y (a|⟨z,a,b⟩)
    · exact .inl (isoBit h.iso _ _ a)
    exact .inr ⟨more q.neg z,isoBit h.iso _ _ a,isoBit h.iso _ _ b⟩
  · exact Prod.ext rfl h.zero
  · exact Prod.ext rfl h.ones

theorem wideSym (h : Good q) : ∀ x y, (wide q).step x y → (wide q).step y x := by
  rintro x y (a|⟨z,a,b⟩)
  · exact .inl (symBit h.symm _ _ a)
  exact .inr ⟨z,symBit h.symm _ _ b,symBit h.symm _ _ a⟩

def wideBase (s : Base q D) : Base (wide q) (2*D) where
  z i := (decide (i%2=1),s.z (i/2))
  fst := by simp [wide,fix,s.fst]
  lst := by
    have := s.pos
    exact Prod.ext (decide_eq_true (by omega)) (by rw [show (2*D-1)/2=D-1 by omega]; exact s.lst)
  cover := by
    rintro ⟨b,x⟩
    obtain ⟨i,t,rfl⟩ := s.cover x
    cases b
    · exact ⟨2*i,by omega,by simp [show (2*i)%2=0 by omega]⟩
    exact ⟨2*i+1,by omega,by simp [show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]⟩
  inject := by
    intro i j a b h
    have f := s.inject (i/2) (j/2) (by omega) (by omega) (congrArg Prod.snd h)
    have t : decide (i%2=1) = decide (j%2=1) := congrArg Prod.fst h
    have : i%2=1 ↔ j%2=1 := by simpa using (Bool.eq_iff_iff.mp t)
    omega
  edge := by
    intro i e
    have u : decide (i%2=1) ≠ decide ((i+1)%2=1) := by simp;omega
    by_cases a : i%2=0
    · exact .inl (.inl ⟨u,congrArg s.z (by omega)⟩)
    refine .inr ⟨(decide ((i+1)%2=1),s.z (i/2)),.inl ⟨u,rfl⟩,.inr ⟨rfl,?_⟩⟩
    change q.step (s.z (i/2)) (s.z ((i+1)/2))
    rw [show (i+1)/2=i/2+1 by omega]
    exact s.edge _ (by omega)
  pos := by have := s.pos; omega
  even := by omega

theorem evenWide (k : Nat) : (sq (strings (2*(2*k+1+1+1+1)))).cyclic := by
  let q := cube k
  obtain ⟨D,⟨s⟩⟩ := base k
  obtain ⟨c⟩ := (wideBase s).mkChart (wideNeg (negates k)) (wideSym (good k))
  have h := c.cycle (wideBase s).pos (wideBase s).even
  let e := bothHalves (addBit (addBit (addBit (oddBlock k).b)))
  apply sqMap e.back
  let T := BitStep q.step
  let F := BitStep (BitStep T)
  let B := BitStep (BitStep (short T))
  have g : ∀ x y, B x y → short F x y := by
    intro x y a
    apply bitShort
    rcases a with t|⟨u,v⟩
    · exact .inl t
    exact .inr ⟨u,bitShort _ _ v⟩
  have p : ∀ x y, edge B x y → short (edge F) x y := by
    intro x y a
    apply halfShort
    rcases a with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨u,g _ _ v⟩
    exact .inr ⟨u,g _ _ v⟩
  exact extendCyclic (R:=Halves.equiv (more (more (more q.neg)))) p h
end Literal

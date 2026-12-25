import Index
namespace Eight.Halves
open Ring
namespace Base
variable {q : Cube} {D : Nat} (s : Base q D) (h : Negates q)
def rot (i : Nat) : Bool × q.W :=
  if i<D then (false,s.z i) else (true,q.neg (s.z (i-D)))
include h in
theorem rotSur : ∀ x, ∃ i, i<2*D ∧ s.rot i=x := by
  rintro ⟨b,x⟩;cases b
  · obtain ⟨i,t,e⟩ := s.cover x
    exact ⟨i,by omega,by simp [rot,t,e]⟩
  obtain ⟨i,t,e⟩ := s.cover (q.neg x)
  exact ⟨i+D,by omega,by simp [rot,e,h.inv]⟩

include h in
theorem rotInj (i j : Nat) (a : i<2*D) (b : j<2*D) (e : s.rot i=s.rot j) : i=j := by
  unfold rot at e
  split at e <;> split at e <;> simp at e
  · exact s.inject _ _ (by omega) (by omega) e
  have w := congrArg q.neg e
  rw [h.inv,h.inv] at w
  have := s.inject _ _ (by omega) (by omega) w
  omega

include h in
theorem next (i j : Nat) (_a : i<2*D) (b : j<2*D)
    (t : i+1=j ∨ i+1=2*D ∧ j=0) : BitStep q.step (s.rot i) (s.rot j) := by
  have p := s.pos
  rcases t with rfl|⟨e,rfl⟩
  · by_cases v : i+1<D
    · simp only [rot,if_pos v,if_pos (show i<D by omega)]
      exact .inr ⟨rfl,s.edge _ v⟩
    by_cases w : i<D
    · have : i=D-1 := by omega
      simp only [rot,if_neg v,if_pos w]
      exact .inl ⟨by simp,by simp [this,s.lst,s.fst,h.zero,show D-1+1=D by omega]⟩
    simp only [rot,if_neg v,if_neg w]
    refine .inr ⟨rfl,?_⟩
    rw [show i+1-D=i-D+1 by omega]
    exact h.iso _ _ (s.edge _ (by omega))
  simp only [rot,if_neg (show ¬i<D by omega),if_pos p]
  exact .inl ⟨by simp,by simp [show i-D=D-1 by omega,s.lst,s.fst,h.ones]⟩

include h in
theorem nearStep (sym : ∀ x y, q.step x y → q.step y x) (i j : Nat) (a : i<2*D) (b : j<2*D)
    (t : near D i j) : BitStep q.step (s.rot i) (s.rot j) := by
  rcases t with u|u|u|u
  · exact s.next h i j a b (.inl u)
  · exact symBit sym _ _ (s.next h j i b a (.inl u))
  · exact s.next h i j a b (.inr u)
  exact symBit sym _ _ (s.next h j i b a (.inr u))

include h in
theorem opp (i j : Nat) (a : i<2*D) (b : j<2*D) (t : i+D=j ∨ j+D=i) :
    more q.neg (s.rot i)=s.rot j := by
  rcases t with rfl|rfl
  · simp [rot,more,show i<D by omega]
  simp [rot,more,show j<D by omega,show ¬j+D<D by omega,h.inv]

def half (e : Bool) (i : Nat) : Bool × Bool × q.W :=
  (e, if e then more q.neg (s.rot i) else s.rot i)

include h in
include s in
theorem mkChart (sym : ∀ x y, q.step x y → q.step y x) :
    Nonempty (Chart D (more (more q.neg)) (BitStep (BitStep q.step))) := by
  have inv : ∀ x, more q.neg (more q.neg x)=x := by rintro ⟨a,y⟩;simp [more,h.inv]
  refine ⟨s.half,?_,?_,?_,isoBit (isoBit h.iso),?_,?_⟩
  · rintro ⟨e,x⟩;cases e
    · obtain ⟨i,t,f⟩ := s.rotSur h x
      exact ⟨false,i,t,by simp [half,f]⟩
    obtain ⟨i,t,f⟩ := s.rotSur h (more q.neg x)
    exact ⟨true,i,t,by simp [half,f,inv]⟩
  · intro e f i j a b w
    have p : e=f := congrArg Prod.fst w
    subst f;refine ⟨rfl,s.rotInj h i j a b ?_⟩
    cases e
    · exact congrArg Prod.snd w
    have z : more q.neg (s.rot i)=more q.neg (s.rot j) := congrArg Prod.snd w
    simpa only [inv] using congrArg (more q.neg) z
  · intro e i;cases e
    · rfl
    exact Prod.ext rfl (inv _)
  · intro e i j a b w
    have z := s.nearStep h sym i j a b w
    cases e
    · exact .inr ⟨rfl,z⟩
    exact .inr ⟨rfl,isoBit h.iso _ _ z⟩
  intro e i j a b w
  cases e
  · exact .inl ⟨by change false≠true;decide, (s.opp h j i b a w.symm).symm⟩
  exact .inl ⟨by change true≠false;decide,s.opp h i j a b w⟩
end Base

/-- A half has 2k+3 bits. The involution swaps halves of equal length.
Equivalence includes whole-word complement. Closing is on actual words. -/
theorem evenNeckties (k : Nat) :
    Chart.Cycle (BitStep (BitStep (cube k).step)) (more (more (cube k).neg)) := by
  obtain ⟨D,⟨s⟩⟩ := base k
  obtain ⟨c⟩ := s.mkChart (negates k) (good k).symm
  exact c.cycle s.pos s.even
end Eight.Halves

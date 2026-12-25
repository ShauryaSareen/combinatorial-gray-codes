import OddTies
namespace Eight
/-- Additional coordinates that are fixed by the involution. -/
def fix (q : Cube) : Cube where
  W := Bool × q.W
  step := BitStep q.step
  zero := (false,q.zero)
  ones := (true,q.ones)
  colour := fun z => xor z.1 (q.colour z.2)
  mid := fun z => z.1
  rev := fun z => (z.1,q.rev z.2)
  neg := fun z => (!z.1,q.neg z.2)
  ordinary := fun z => q.ordinary z.2
  both := fun z => z.1=false ∧ q.ordinary z.2

def extra (k : Nat) : Nat → Cube
| 0 => cube k
| n+1 => fix (extra k n)

structure Ready (q : Cube) : Prop where
  symm : ∀ x y, q.step x y → q.step y x
  commute : ∀ x, q.rev (q.neg x)=q.neg (q.rev x)
  repr : Transversal q.ordinary (R q)
  path : ∃ x y, Span q.step q.ordinary x y

theorem ready (k n : Nat) : Ready (extra k n) := by
  induction n with
  | zero => exact ⟨(good k).symm,(good k).nr,(good k).reg,_,_,(paths k).ordinary⟩
  | succ n ih =>
    let q := extra k n
    change Ready (fix q)
    constructor
    · exact symBit ih.symm
    · rintro ⟨a,x⟩;simp only [fix];exact congrArg (_,·) (ih.commute x)
    · constructor
      · rintro ⟨a,x⟩
        obtain ⟨v,r,m⟩ := ih.repr.1 x
        exact ⟨(a,v),r,by simpa [R,fix] using m⟩
      rintro ⟨a,x⟩ ⟨b,y⟩ i j (p|p)
      · exact p
      simp only [fix,Prod.mk.injEq] at p
      exact Prod.ext p.1 (ih.repr.2 x y i j (.inr p.2))
    obtain ⟨x,y,s⟩ := ih.path
    exact ⟨_,_,s.twice ih.symm false⟩

theorem withFixed (k n : Nat) : ∃ l, Code (extra k n) l := by
  cases n with
  | zero => exact oddNeckties k
  | succ n =>
    let q := extra k n
    have h : Ready q := ready k n
    obtain ⟨x,y,g⟩ := h.path
    obtain ⟨l,d,f,r⟩ := (g.layer false).list
    change ∃ l, Code (fix q) l
    refine ⟨l,d,r.walk,?_⟩
    have e : (fun i => i∈l) = (fix q).both := funext fun a => propext (f a)
    erw [e]
    constructor
    · rintro ⟨a,u⟩
      cases a
      · obtain ⟨w,m,t⟩ := h.repr.1 u
        exact ⟨(false,w),⟨rfl,m⟩,.inl (by simpa [fix,R] using t)⟩
      obtain ⟨w,m,t⟩ := h.repr.1 (q.neg u)
      exact ⟨(false,w),⟨rfl,m⟩,.inr (by simpa [fix,R,h.commute] using t)⟩
    rintro ⟨a,u⟩ ⟨b,v⟩ p z m
    simp only [fix] at p z
    obtain ⟨rfl,i⟩ := p
    obtain ⟨rfl,j⟩ := z
    have t : R q u v := by simpa [fix,RC,R] using m
    exact congrArg (false,·) (h.repr.2 u v i j t)
end Eight

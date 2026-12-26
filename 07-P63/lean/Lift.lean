import Foundation

/-!
Conditional, general cyclic lift. The path has one representative per orbit,
its closing move advances by one block, and that advance cycles the colors.
The conclusion explicitly gives a bijection in block order and a unique
occurrence of every color at each within-block edge index.
-/
namespace StarLift
variable {m d : Nat} [NeZero m] [NeZero d] {V : Type}
def next (j : Fin m) : Fin m :=
  if h : j.val+1<m then ⟨j.val+1,h⟩ else 0

def follows (j : Fin m) (i : Fin d) : Fin m × Fin d :=
  if i.val+1<d then (j,next i) else (next j,0)

def Balanced (E : V → V → Fin m → Prop) (walk : Fin m × Fin d → V)
    (color : Fin m × Fin d → Fin m) : Prop :=
  (∀ v, ∃ z, walk z = v) ∧
  (∀ z z', walk z = walk z' → z = z') ∧
  (∀ j i, E (walk (j,i)) (walk (follows j i)) (color (j,i))) ∧
  (∀ i b, ∃ j, color (j,i) = b ∧ ∀ t, color (t,i) = b → t = j)

theorem cyclicLift (E : V → V → Fin m → Prop)
    (act : Fin m → V → V) (rotate : Fin m → Fin m → Fin m)
    (p : Fin d → V) (c : Fin d → Fin m)
    (cover : ∀ v, ∃ i j, act j (p i) = v)
    (different : ∀ i k j l, act j (p i) = act l (p k) → i = k)
    (free : ∀ v j l, act j v = act l v → j = l)
    (fullColors : ∀ a b, ∃ j, rotate j a = b ∧ ∀ t, rotate t a = b → t = j)
    (shift : ∀ j v, act j (act (next 0) v) = act (next j) v)
    (auto : ∀ j x y b, E x y b → E (act j x) (act j y) (rotate j b))
    (path : ∀ i, E (p i) (if i.val+1<d then p (next i)
          else act (next 0) (p 0)) (c i)) :
    Balanced E (fun z : Fin m × Fin d => act z.1 (p z.2))
      (fun z => rotate z.1 (c z.2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    obtain ⟨i,j,h⟩ := cover v
    exact ⟨(j,i),h⟩
  · rintro ⟨j,i⟩ ⟨l,k⟩ h
    have e := different i k j l h
    subst k
    have e := free (p i) j l h
    subst l
    rfl
  · intro j i
    have h := auto j _ _ _ (path i)
    by_cases hl : i.val+1<d
    · simpa [follows, hl] using h
    · simpa [follows, hl, shift] using h
  · intro i b
    exact fullColors (c i) b

theorem totalAfterChange (a b j : Int) (cancel : a+b=0) (hj : j=1 ∨ j= -1) :
    (a+b-j+2*j=1 ∨ a+b-j+2*j= -1) := by omega

#print axioms cyclicLift
#print axioms totalAfterChange
end StarLift

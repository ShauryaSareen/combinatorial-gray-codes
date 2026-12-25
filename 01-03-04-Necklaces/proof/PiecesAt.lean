import Live
namespace DD.Blocks
variable {n : Nat} {x y : W} {J : Job n}

theorem Job.first (J : Job n) : Marked J J.D.A := by
  have b := J.jump
  have u := (J.D.tAhead J.size).tr (J.D.tCut J.size).lt
  exact ⟨Or.inl ⟨false,rfl⟩,.terminal b.lt.le u.le,b.bx,b.px⟩

theorem Job.last (J : Job n) : Marked J (flip J.D.A (J.h+1) J.h) := by
  have b := J.jump
  have u := (J.D.tAhead J.size).tr (J.D.tCut J.size).lt
  exact ⟨Or.inl ⟨true,rfl⟩,.terminal (irr _) (b.lt.tr u).le,b.by',b.py⟩

namespace Live
variable (S : Live J)

abbrev E := Allow J.jump.pos S.q
noncomputable abbrev p (S : Live J) := S.idx J.D.A

theorem suffixPos : S.idx (flip J.D.A (J.h+1) J.h)=S.p+1 :=
  S.linked J.first J.last J.jump

theorem sub {i j : Nat} {a b : Word n} (v : At S.l i a) (w : At S.l j b)
    (o : i≤j) (ok : j≤S.p ∨ S.p<i) :
    Route S.E a (cut S.l i (j+1)) b := by
  apply routeCut v w o
  intro k x y l r u t
  obtain ⟨d,f,h⟩ := u.next t
  rcases S.walk.walk _ _ d f h with e|⟨K,m,c⟩
  · exact Or.inl e
  rcases List.mem_cons.mp m with g|g
  · subst K
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have b : k=S.p := u.posEq (S.atIdx J.first) S.nd
      omega
    have b : k+1=S.p := t.posEq (S.atIdx J.first) S.nd
    have c := u.posEq (S.atIdx J.last) S.nd
    rw [S.suffixPos] at c;omega
  exact Or.inr ⟨K,g,c⟩

theorem between (a : Marked J x) (b : Marked J y) (o : S.idx x≤S.idx y) (u : S.idx y≤S.p) :
    Route S.E (tag n x) (cut S.l (S.idx x) (S.idx y+1)) (tag n y) :=
  S.sub (S.atIdx a) (S.atIdx b) o (.inl u)

theorem start (a : Marked J x) (u : S.idx x≤S.p) :
    Route S.E S.a (cut S.l 0 (S.idx x+1)) (tag n x) :=
  S.sub (routeEnds S.walk).1 (S.atIdx a) (by omega) (.inl u)

theorem finish : Route S.E J.after (cut S.l (S.p+1) S.l.length) S.b := by
  have z := S.atIdx J.last
  rw [S.suffixPos] at z
  have a := z.lt
  have f := S.sub z (routeEnds S.walk).2 (by omega) (Or.inr (by omega))
  rw [show S.l.length-1+1=S.l.length by omega] at f;exact f

theorem link (a : Marked J x) (b : Marked J y) (e : Edge x y n) :
    S.E (tag n x) (tag n y) := Or.inl (taggedDirect _ a.2.2.2 b.2.2.2 e)

theorem sym {a b : Word n} (e : S.E a b) : S.E b a := symmetry _ _ _ _ e

end Live
end DD.Blocks

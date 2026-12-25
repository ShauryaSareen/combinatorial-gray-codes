import Marked
namespace DD.Blocks.Data
variable {h m H M : Nat} {w : W} (D : Data h)

inductive Zone (D : Data h) (m : Nat) (w : W) : Prop where
| terminal (lo : flip D.A (h+1) h ≼ w) (hi : w ≼ D.tailW m true)
| short (e : m=2) (lo : D.seg (m+1) (m-1) false ≼ w) (hi : w ≼ D.seg (m+1) m false)
| long (e : 4≤m) (s t : W) (a : s 1=false) (b : t 1=false)
    (lo : D.aux (m+1) s ≼ w) (hi : w ≼ D.aux (m+1) t)

def Signature (w : W) (h : Nat) := Later w (h+1) ∨ ∀ i, 0<i → i<h+1 → w i=false

theorem specialSign (e : D.G=D.A) (u : ∀ i, 0<i → i≤h+1 → P D.A i=true)
    (p : EqP w D.G (h+1)) : Signature w h := by
  right
  intro i a b
  rw [p i b,e]
  have q := u (i+1) (by omega) (by omega)
  rw [P,u i a (by omega)] at q
  cases z : D.A i <;> simp_all

theorem auxSign (size : 2≤m) (s : W)
    (p : EqP w (D.aux (m+1) s) ((h+1)*2+h)) : Signature w h := by
  rcases D.kind with a|a
  · left
    have b := D.seq s (show 1<m+1 by omega)
    have c := D.seq s (show 2<m+1 by omega)
    simp only [blk,if_neg (show (1:Nat)≠0 by omega),if_true,a.2.2.2,Nat.mul_one] at b
    simp only [blk,if_neg (show (2:Nat)≠0 by omega),if_neg (show (2:Nat)≠1 by omega),Nat.mul_two] at c
    have e := (p.tail (j:=h+1) (k:=h+1) (by omega)).tr b
    have f := (p.tail (j:=h+1+(h+1)) (k:=h) (by omega)).tr (c.sub (by omega))
    refine ⟨?_,?_,_,D.altRoot (s 1),e⟩
    · simpa [R] using (e 0 (by omega)).trans (D.headAlt _)
    exact ((e.sub (by omega)).tr (altPre _).sym).tr ((altPre _).tr f.sym)
  exact D.specialSign a.1 a.2.1 ((p.sub (by omega)).tr (D.init s (by omega)))

theorem zoneSign (size : 2≤m) (bw : Big w) (pw : Per w ((h+1)*(m+1))) (z : D.Zone m w) :
    Signature w h := by
  cases z with
  | terminal lo hi => exact Or.inl (D.termSignature size bw pw lo hi)
  | short e lo hi =>
    by_cases l : D.seg (m+1) (m-1) false=w
    · rw [← l];exact D.auxSign size _ (erefl _ _)
    by_cases u : w=D.seg (m+1) m false
    · rw [u];exact D.auxSign size _ (erefl _ _)
    exact False.elim ((D.firstCut size (by omega)).gap w pw bw (lo.strict l) (hi.strict u))
  | long e s t a b lo hi =>
    apply D.auxSign size s
    apply EqP.sym
    apply interval lo hi
    apply before (by omega) (by omega) (D.segFlip (by omega) s t) (by omega)
    intro i v
    apply D.sameCell
    rcases (show i=0 ∨ i=1 by omega) with f|f
    · exact Or.inl f
    right;rw [f,a,b]

theorem separate (E : Data H) (order : h<H) (sz : 2≤M) (even : m%2=0)
    (eq : (h+1)*(m+1)=(H+1)*(M+1)) (bw : Big w) (pw : Per w ((H+1)*(M+1)))
    (ep : D.Endpoint m w) (z : E.Zone M w) : False := by
  have len : 3*(H+1)≤(h+1)*(m+1) := by
    rw [eq,Nat.mul_comm 3];exact Nat.mul_le_mul_left _ (by omega)
  have m4 : 4≤m := by
    apply Classical.byContradiction;intro v
    have p := Nat.mul_le_mul_left (h+1) (show m+1≤3 by omega)
    rw [Nat.mul_comm (h+1) 3] at p;omega
  obtain ⟨s,L⟩ := D.earlierSignature m4 ep
  rcases E.zoneSign sz bw pw z with R|R
  · exact incompatible L R (by omega) E.odd len D.odd
  have := R (h+1) (by omega) (by omega);rw [L.first] at this;contradiction
end DD.Blocks.Data

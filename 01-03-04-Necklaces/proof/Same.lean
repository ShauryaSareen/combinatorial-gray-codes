import Disjoint
namespace DD.Blocks.Data
variable {h m : Nat} {w x y : W} (D E : Data h)

theorem vb : value (flip D.A (h+1) h) (h+1) + 1 = value D.A (h+1) := by
  have p := altPar (x:=D.A) (h:=h) true
  rw [D.ao] at p
  change P (flip D.A (h+1) h) (h+1)=false at p
  rw [value,value.eq_2 D.A h,p,D.ao,(flipP D.A (show h<h+1 by omega)).value_eq]
  simp

theorem transfer {n : Nat} (u : value x n < value y n) : x ≺ y :=
  LeG.strict (fun z => Nat.not_lt_of_ge (aheadVal z n) u) (by intro e;rw [e] at u;omega)

theorem across (ord : D.A ≺ E.A) (size : 2≤m) (s : W) :
    D.aux (m+1) s ≺ flip E.A (h+1) h := by
  let B := flip E.A (h+1) h
  have bp : Per B (h+1) := loopPer _ _
  have H := (rank_lt D.prim.2.1 E.prim.2.1 E.prim.1).mpr ord
  have a : D.A ≺ B := by
    apply transfer (n:=h+1)
    have g := E.vb
    have f : D.A≠B := by
      intro e
      have t := D.ao
      rw [e] at t
      have u := altPar (x:=E.A) (h:=h) true
      rw [E.ao] at u
      change P B (h+1)=false at u
      rw [u] at t;contradiction
    have t : value D.A (h+1)≠value B (h+1) := fun h => f (rankUnique D.prim.2.1 bp D.prim.1 h)
    unfold B at *;omega
  have v := (rank_lt D.prim.2.1 bp D.prim.1).mpr a
  have u := D.init s (show 0<m+1 by omega)
  rcases D.kind with C|C
  · have l : D.G ≼ B := fun z => C.1.gap B bp (E.tert 0).by' a z
    by_cases e : D.G=B
    · rw [e] at u
      refine u.up (u.par.trans (e ▸ C.2.2.1)) ?_
      have t := D.seq s (show 1<m+1 by omega)
      simp only [blk,Nat.mul_one,if_neg (show (1:Nat)≠0 by omega),if_true,C.2.2.2] at t
      apply transfer (n:=h+1)
      rw [t.value_eq,show R B (h+1)=B from bp]
      cases s 1
      · exact v
      have q := D.vb;unfold alt;simp;omega
    apply transfer (n:=h+1)
    rw [u.value_eq]
    exact (rank_lt C.1.px bp D.prim.1).mpr (l.strict e)
  have t := topRank C.2.1
  have y := bound E.A (h+1)
  omega

theorem zoneLo (size : 2≤m) (z : D.Zone m w) : flip D.A (h+1) h ≼ w := by
  have p := ((D.tert m).lt.tr (D.tAhead size)).tr (D.tCut size).lt
  cases z with
  | terminal lo _ => exact lo
  | short _ lo _ => exact (p.tr (D.auxAhead size _)).le.tr lo
  | long _ _ _ _ _ lo _ => exact (p.tr (D.auxAhead size _)).le.tr lo

theorem zoneHi (ord : D.A ≺ E.A) (size : 2≤m) (z : D.Zone m w) :
    w ≺ flip E.A (h+1) h := by
  cases z with
  | terminal _ hi => exact hi.lt ((D.auxAhead size D.A).tr (D.across E ord size _))
  | short _ _ hi => exact hi.lt (D.across E ord size _)
  | long _ _ _ _ _ _ hi => exact hi.lt (D.across E ord size _)

theorem sameLength (ne : D.A≠E.A) (size : 2≤m) (p : D.Zone m w) (q : E.Zone m w) :
    False := by
  rcases total D.A E.A with z|z
  · exact E.zoneLo size q (D.zoneHi E (z.strict ne) size p)
  exact D.zoneLo size p (E.zoneHi D (z.strict (Ne.symm ne)) size q)
end DD.Blocks.Data

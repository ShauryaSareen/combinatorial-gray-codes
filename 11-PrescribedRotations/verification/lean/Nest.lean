import CutOrder
namespace DD.Blocks
theorem fromGuard {α : Type} {R : α → α → Prop} {f : α → Bool} {x y : α} {l : List α}
    (h : Guarded R f x l y) : Ladder R x l y := by
  cases h with
  | base a b c _ _ _ => exact .base a b c
  | wrap a b c d e _ _ => exact .wrap a b c d e
namespace Live
variable {h m t u : Nat} {D : Data h} {size : 2≤m} {ev : m%2=0}
local notation (name := NestTokenJ) "J" => Job.mk h m D size ev rfl
local notation (name := NestTokenN) "N" => (h+1)*(m+1)
local notation (name := NestTokenX) "X" => D.seg (m+1)
local notation (name := NestTokenT) "T" => D.tailW m
local notation (name := NestTokenU) "U" => X m false
local notation (name := NestTokenV) "V" => X (m-1) false

set_option maxHeartbeats 1800000
theorem nested {t : Nat} (S : Live J) (l : 4≤m) (a : 2≤t) (lim : t+2≤m) (e : t%2=0)
    (w : W) (mw : Marked J w) (last : S.idx w<S.p)
    (below : ∀ u, t<u → u≤m → ∀ b, S.idx (X u b)<S.idx w) :
    Guarded S.E (keep S.q) (tag N U) (cut S.l (S.idx (X t false)) (S.idx w+1)) (tag N w) := by
  have p := longMark (D:=D) (size:=size) (ev:=ev) l a false
  by_cases g : t+2=m
  · have o := S.evenLt l a (show t<m by omega) (Nat.le_refl m) e false false
    have r := below (m-1) (by omega) (by omega) false
    have marked : Marked J U ∧ Marked J V := zeroMarks
    have c : Edge V (X t false) N := by
      rw [show m-1=t+1 by omega];exact D.neighbours (by omega) (by omega) _
    have j := S.zeroPos
    have left := S.between p marked.1 (Nat.le_of_lt o) (by omega)
    have right := S.between marked.2 mw (Nat.le_of_lt r) (Nat.le_of_lt last)
    have link := S.sym (S.link marked.2 p c)
    have z := Guarded.base left link right (S.silentAux l a (by omega)) (S.off marked.1) (S.off mw)
    rw [←j,cut_join S.l (by omega) (by omega)] at z
    exact z
  have v : t+4≤m := by omega
  have m1 : Marked J (X (t+1) false) := longMark l (by omega) _
  have m2 : Marked J (X (t+1) true) := longMark l (by omega) _
  have m3 : Marked J (X (t+2) true) := longMark l (by omega) _
  have j := below (t+1) (by omega) (by omega) false
  have k := below (t+1) (by omega) (by omega) true
  have f := below (t+2) (by omega) (by omega) true
  have d := S.evenLt l a (show t<t+2 by omega) (by omega) e false true
  have b := S.oddPos l (show 2≤t+1 by omega) (by omega) (by omega)
  have c := S.evenPos l (show 2≤t+2 by omega) (by omega) (by omega)
  have left := S.between p m3 (Nat.le_of_lt d) (by omega)
  have right := S.between m2 mw (Nat.le_of_lt k) (Nat.le_of_lt last)
  have link1 := S.link m1 p (D.neighbours (by omega) (by omega) false)
  have link2 := S.link m3 m2 (D.neighbours (by omega) (by omega) true)
  have ord : ∀ u, t+1<u → u≤m → ∀ b, S.idx (X u b)<S.idx (X (t+1) false) :=
    fun u r h b => S.oddLt l (by omega) r h (by omega) false b
  have u := ord (t+2) (by omega) (by omega) false
  have sub := S.nested l (show 2≤t+2 by omega) v (by omega) _ m1 (by omega)
    (fun i r h => ord i (by omega) h)
  rw [c] at sub
  rw [b] at right
  have cl : ((cut S.l (S.idx (X t false)) (S.idx (X (t+2) true)+1)) ++
      cut S.l (S.idx (X (t+2) true)+1) (S.idx (X (t+1) false)+1)).filter (keep S.q)=[] := by
    rw [cut_join S.l (by omega) (by omega)];exact S.silentAux l a (by omega)
  have z := Guarded.wrap (fromGuard sub) left right link1 link2 cl (S.off mw)
  rw [cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega)] at z
  exact z
termination_by m-t
decreasing_by omega
end Live
end DD.Blocks

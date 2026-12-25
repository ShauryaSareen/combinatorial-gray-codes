import PiecesAt
namespace DD.Blocks.Live
variable {h m t u : Nat} {D : Data h} {size : 2≤m} {ev : m%2=0}
local notation "J" => Job.mk h m D size ev rfl
local notation "N" => (h+1)*(m+1)
local notation "X" => D.seg (m+1)
local notation "T" => D.tailW m
local notation "U" => X m false
local notation "V" => X (m-1) false

theorem termMark (b : Bool) : Marked J (T b) := by
  have c := D.tCut size
  have l := (D.tert m).lt.tr (D.tAhead size)
  cases b
  · exact ⟨.inr (.inl ⟨_,rfl⟩),.terminal l.le c.lt.le,c.by',c.py⟩
  exact ⟨.inr (.inl ⟨_,rfl⟩),.terminal (l.tr c.lt).le (irr _),c.bx,c.px⟩

theorem longMark (l : 4≤m) (a : 2≤t) (b : Bool) : Marked J (X t b) := by
  have r : Data.run (m+1) t b 1=false := by simp [Data.run,show ¬t≤1 by omega,show m≠1 by omega]
  exact ⟨.inr (.inr ⟨_,_,.inl a,rfl⟩),.long l _ _ r r (irr _) (irr _),
    D.segBig (by omega) _ _,D.segPer _ _ _⟩

theorem zeroMarks : Marked J U ∧ Marked J V := by
  have c := D.firstCut size ev
  by_cases e : m=2
  · exact ⟨⟨.inr (.inr ⟨_,_,.inr e,rfl⟩),.short e c.lt.le (irr _),c.bx,c.px⟩,
      ⟨.inr (.inr ⟨_,_,.inr e,rfl⟩),.short e (irr _) c.lt.le,c.by',c.py⟩⟩
  exact ⟨longMark (by omega) size _,longMark (by omega) (by omega) _⟩

theorem zeroPos (S : Live J) : S.idx V=S.idx U+1 := S.linked zeroMarks.1 zeroMarks.2 (D.firstCut size ev)
theorem termPos (S : Live J) : S.idx (T false)=S.idx (T true)+1 :=
  S.linked (termMark _) (termMark _) (D.tCut size)
theorem jumpPos (S : Live J) : S.idx (T false)<S.p := S.cmp (termMark _) (J).first (D.tAhead size)
theorem priorTerm (S : Live J) {b : Bool} (a : Marked J (X t b)) : S.idx (X t b)<S.idx (T true) :=
  S.cmp a (termMark _) (D.auxAhead size _)

theorem evenPos (S : Live J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=0) :
    S.idx (X t false)=S.idx (X t true)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem oddPos (S : Live J) (l : 4≤m) (a : 2≤t) (v : t≤m) (b : t%2=1) :
    S.idx (X t true)=S.idx (X t false)+1 := by
  have c := D.lastCut a v
  simp [Data.left,Data.right,b] at c
  exact S.linked (longMark l a _) (longMark l a _) c

theorem evenLt (S : Live J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=0) (c d : Bool) :
    S.idx (X t c)<S.idx (X u d) := by
  have e := D.earlier a r v c d
  rw [if_pos b] at e
  exact S.cmp (longMark l a _) (longMark l (by omega) _) e

theorem oddLt (S : Live J) (l : 4≤m) (a : 2≤t) (r : t<u) (v : u≤m) (b : t%2=1) (c d : Bool) :
    S.idx (X u d)<S.idx (X t c) := by
  have e := D.earlier a r v c d
  rw [if_neg (by omega)] at e
  exact S.cmp (longMark l (by omega) _) (longMark l a _) e

theorem silentAux (S : Live J) {b c : Bool} (l : 4≤m) (a : 2≤t) (r : 2≤u) :
    (cut S.l (S.idx (X t b)) (S.idx (X u c)+1)).filter (keep S.q)=[] := by
  apply S.silent (longMark l a b) (longMark l r c) (by omega) (by omega)
  intro w lo hi
  apply Data.Zone.long l _ _ _ _ lo hi <;> simp [Data.run,show ¬t≤1 by omega,show ¬u≤1 by omega,show m≠1 by omega]

theorem silentTerm (S : Live J) : (cut S.l (S.idx (T false)) (S.p+1)).filter (keep S.q)=[] := by
  apply S.silent (termMark false) (J).first (by omega) (by exact Nat.le_refl _)
  intro w lo hi
  exact .terminal ((J).jump.lt.le.tr lo) (hi.tr (D.tCut size).lt.le)
end DD.Blocks.Live

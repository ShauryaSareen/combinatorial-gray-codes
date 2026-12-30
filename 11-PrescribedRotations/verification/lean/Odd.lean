import Nest
namespace DD.Blocks
namespace Live
variable {h m t u : Nat} {D : Data h} {size : 2≤m} {ev : m%2=0}
local notation (name := OddTokenJ) "J" => Job.mk h m D size ev rfl
local notation (name := OddTokenN) "N" => (h+1)*(m+1)
local notation (name := OddTokenX) "X" => D.seg (m+1)
local notation (name := OddTokenT) "T" => D.tailW m
local notation (name := OddTokenU) "U" => X m false
local notation (name := OddTokenV) "V" => X (m-1) false

set_option maxHeartbeats 1600000
theorem patched (S : Live J) :
    Pieces S.E (keep S.q) S.a S.l S.b := by
  have z : Marked J U ∧ Marked J V := zeroMarks
  have a : Marked J (T true) := termMark _
  have b : Marked J (T false) := termMark _
  have t := S.termPos
  have j := S.jumpPos
  have eqp : S.idx (J).D.A=S.p := rfl
  have endlen : S.p+1<S.l.length := by
    rw [←S.suffixPos];exact (S.atIdx (J).last).lt
  have endpart := S.between b (J).first (by exact Nat.le_of_lt j) (Nat.le_refl _)
  have linkA := S.link z.1 (J).first (D.openLink size)
  have linkB := S.link a (J).last (D.closeLink size)
  by_cases small : m=2
  · have c := S.zeroPos
    have f := S.priorTerm z.2
    have start := S.start z.1 (by omega)
    have mid := S.between z.2 a (by omega) (by omega)
    have edge : Edge V (T false) N := by subst m;exact D.shortLink
    have link := S.sym (S.link z.2 b edge)
    have s := Pieces.three start mid endpart S.finish linkA link linkB
      (S.off z.1) (S.off a) (S.off (J).first) S.silentTerm
    rw [c,t,cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega),
      cut_join S.l (by omega) (by omega),cut_all] at s
    exact s
  have l : 4≤m := by omega
  have a1 : Marked J (X 2 true) := longMark l (by omega) _
  have a2 : Marked J (X 2 false) := longMark l (by omega) _
  have c := S.evenPos l (show 2≤2 by omega) (by omega) (by omega)
  have f := S.priorTerm a2
  have start := S.start a1 (by omega)
  have mid := S.nested l (show 2≤2 by omega) (by omega) (by omega) _ a (by omega)
    (fun _ e _ _ => S.priorTerm (longMark l (by omega) _))
  have link : S.E (tag N (X 2 true)) (tag N (T false)) := by
    left
    apply taggedEdge _ a1.2.2.2 b.2.2.2 (i:=0) (j:=(h+1)*m)
    rw [r0];exact D.longLink l
  have s := Pieces.large start mid endpart S.finish link (S.sym linkA) linkB
    (S.off a1) (S.off (J).first) S.silentTerm
  rw [c,t,cut_join S.l (by omega) (by omega),cut_join S.l (by omega) (by omega),
    cut_join S.l (by omega) (by omega),cut_all] at s
  exact s
end Live

theorem localStep {n : Nat} (hn : 0<n) : Local hn := by
  intro J q order unique l a b m O p pr r
  obtain ⟨h,k,D,z,e,rfl⟩ := J
  let S : Live (Job.mk h k D z e rfl) := ⟨q,a,b,m,l,order,unique,O,p,pr,r⟩
  exact S.patched

end DD.Blocks
namespace DD
/-- A one-bit Gray listing of all binary necklaces at every odd length,
    with explicit choices of representatives. -/
theorem P17_odd {n : Nat} (hn : 0<n) (odd : n%2=1) : ∃ l, Code hn l :=
  Blocks.oddFromLocal hn odd (Blocks.localStep hn)
end DD

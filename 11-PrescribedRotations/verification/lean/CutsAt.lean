import Corners
namespace DD.Blocks.Data
variable {h m t u i j : Nat} (D : Data h)

theorem topCell (size : 2≤m) (t : Nat) (b : Bool) :
    EqP (R (D.seg (m+1) t b) ((h+1)*m)) (alt h D.A b) (h+1) := by
  have s := D.seq (run (m+1) t b) (show m<m+1 by omega)
  simpa [blk,run,show m≠0 by omega,show m≠1 by omega] using s

theorem firstBefore (size : 2≤m) :
    EqP (D.seg (m+1) m false) (D.seg (m+1) (m-1) false) ((h+1)*(m-1)+h) := by
  apply before (by omega) (by omega) (D.segFlip (by omega) _ _) (by omega)
  intro i l;apply D.sameCell;right
  simp [run,show i≠m by omega,show ¬ m≤i by omega,show ¬m-1≤i by omega]

theorem lowerSecond (q : OriginalNext (h+1) D.G D.A) (H : D.H=D.A)
    (size : 2≤m) (s : W) :
    value (R (D.aux (m+1) s) (h+1)) (h+1) < value D.G (h+1) := by
  have g := D.seq s (show 1<m+1 by omega)
  simp only [Nat.mul_one,blk,if_neg (show (1:Nat)≠0 by omega),if_true,H] at g
  rw [g.value_eq]
  have a := (rank_lt q.py q.px q.pos).mpr q.lt
  have z := powerJump D.prim D.big D.ao (Nat.dvd_refl _) q.pos
  cases s 1
  · exact a
  exact Nat.lt_trans ((rank_lt z.py z.px z.pos).mpr z.lt) a

theorem firstCut (size : 2≤m) (even : m%2=0) :
    OriginalNext ((h+1)*(m+1)) (D.seg (m+1) m false) (D.seg (m+1) (m-1) false) := by
  let x := D.seg (m+1) m false
  let y := D.seg (m+1) (m-1) false
  let j := (h+1)*(m-1)+h
  have e : j+1=(h+1)*m := by
    unfold j;rw [Nat.add_assoc,←Nat.mul_succ,show (m-1).succ=m by omega]
  have F : j+1+(h+1)=(h+1)*(m+1) := by rw [e,Nat.mul_succ]
  have px : Per x (j+1+(h+1)) := by rw [F];exact periodic _
  have py : Per y (j+1+(h+1)) := by rw [F];exact periodic _
  have O : P x (j+1)=true := by
    rw [e];unfold x;rw [D.runPar size (Nat.le_refl _) (by omega)];simp [even]
  have E : P y (j+1)=false := by rw [e];exact D.B0Parity size even
  have tx : EqP (R x (j+1)) D.A (h+1) := by rw [e];exact D.topCell size _ false
  have ty : EqP (R y (j+1)) D.A (h+1) := by rw [e];exact D.topCell size _ false
  have bx : Big x := D.segBig (by omega) _ _
  have by' : Big y := D.segBig (by omega) _ _
  have w : EqP x y j := D.firstBefore size
  change OriginalNext _ x y
  rw [←F]
  rcases D.kind with ⟨q,ed,ev,H⟩|⟨_,top,_⟩
  · have u : (h+1)+(h+1)≤j+1 := by rw [e,←Nat.mul_two];exact Nat.mul_le_mul_left _ size
    exact regularCut q ev ed px py bx by' w O E tx ty (D.init _ (by omega)) u
      (D.lowerSecond q H size _) (D.lowerSecond q H size _)
  apply specialCut px py bx by' w O E (tx.tr ty.sym)
  intro a l b;rw [(tx.sub b).par,top _ l b]

theorem lastBefore (size : 2≤m) (t : Nat) (b c : Bool) :
    EqP (D.seg (m+1) t b) (D.seg (m+1) t c) ((h+1)*m+h) := by
  apply before (by omega) (by omega) (D.segFlip (by omega) _ _) (by omega)
  intro i l;apply D.sameCell;right
  simp [run,show i≠m by omega]

def left (m t : Nat) := D.seg (m+1) t (decide (t%2=0))
def right (m t : Nat) := D.seg (m+1) t (decide (t%2≠0))
theorem lastParity (size : 2≤t) (le : t≤m) (b : Bool) :
    P (D.seg (m+1) t b) ((h+1)*(m+1)) = (decide (t%2=0) ^^ (true ^^ b)) := by
  rw [Nat.mul_succ,pa,(D.topCell (by omega) t b).par,altPar,D.ao,D.runPar size le (by omega)]

theorem lastCut (size : 2≤t) (le : t≤m) :
    OriginalNext ((h+1)*(m+1)) (D.left m t) (D.right m t) := by
  have a := D.segPer (m+1) t (decide (t%2=0))
  have b := D.segPer (m+1) t (decide (t%2≠0))
  have p := D.lastParity size le (decide (t%2=0))
  have q := D.lastParity size le (decide (t%2≠0))
  have E : (h+1)*(m+1)=(h+1)*m+h+1 := by rw [Nat.mul_succ, Nat.add_assoc]
  rw [E] at a b p q ⊢
  apply rawNext a b (D.segBig (by omega) _ _) (D.segBig (by omega) _ _)
    (D.lastBefore (by omega) _ _ _)
  · rw [p];by_cases f : t%2=0 <;> simp [f]
  rw [q];by_cases f : t%2=0 <;> simp [f]

theorem earlier (size : 2≤t) (l : t<u) (len : u≤m) (b c : Bool) :
    if t%2=0 then D.seg (m+1) u c ≺ D.seg (m+1) t b
    else D.seg (m+1) t b ≺ D.seg (m+1) u c := by
  have pre : EqP (D.seg (m+1) u c) (D.seg (m+1) t b) ((h+1)*t) := by
    apply agree (by omega) (by omega)
    intro i f;apply D.sameCell;right
    simp [run,show i≠m by omega,show ¬u≤i by omega,show ¬t≤i by omega]
  have q : EqP (R (D.seg (m+1) u c) ((h+1)*t)) D.A (h+1) := by
    simpa [blk,run,show t≠0 by omega,show t≠1 by omega,show t≠m by omega,show ¬ u≤t by omega,alt]
      using D.seq (run (m+1) u c) (show t<m+1 by omega)
  have p : EqP (R (D.seg (m+1) t b) ((h+1)*t)) (flip D.A (h+1) h) (h+1) := by
    simpa [blk,run,show t≠0 by omega,show t≠1 by omega,show t≠m by omega,alt]
      using D.seq (run (m+1) t b) (show t<m+1 by omega)
  have f : First (flip D.A (h+1) h) D.A h :=
    ⟨(flipP _ (by omega)).sym,by simp [flipAt _ (show h<h+1 by omega)],by
      have z := altPar (x:=D.A) (h:=h) true;rw [D.ao] at z;exact z⟩
  have z := f.move p.sym q.sym
  have g := D.runPar size (Nat.le_refl _) (show t<m+1 by omega) b
  split
  · rename_i r;exact pre.sym.down (by simp [g,r]) ⟨h,z⟩
  rename_i r;exact pre.sym.up (by simp [g,r]) ⟨h,z⟩
end DD.Blocks.Data

import Templates
namespace DD.Blocks
namespace Data
variable {h m t u i j : Nat} {s : W} (D : Data h)

def run (m t : Nat) (b : Bool) : W :=
  fun i => if i+1=m then b else decide (t≤i)
def seg (m t : Nat) (b : Bool) := D.aux m (run m t b)

theorem segBig (a : 3≤m) (t : Nat) (b : Bool) : Big (D.seg m t b) := D.canonical a _
theorem segPer (m t : Nat) (b : Bool) : Per (D.seg m t b) ((h+1)*m) := periodic _
theorem segFlip (a : 1≤i) (x y : W) :
    EqP (D.blk x i) (D.blk y i) h := by
  simp only [blk,if_neg (show i≠0 by omega)]
  exact (altPre _).sym.tr (altPre _)

theorem sameCell (x y : W) (e : i=0 ∨ x i=y i) :
    EqP (D.blk x i) (D.blk y i) (h+1) := by
  rcases e with e|e
  · subst i;exact erefl _ _
  rw [blk,blk,e];exact erefl _ _

theorem changeCell (x y : W) (a : 1≤i) (l : i<m) (v : x i=false) (w : y i=true)
    (r : ∀ j, 0<j → j<m → j≠i → x j=y j) :
    Edge (D.aux m x) (D.aux m y) ((h+1)*m) := by
  apply diff (by omega) l
  · simp only [blk,if_neg (show i≠0 by omega),v,w]
    exact altEdge
  intro j b e
  exact D.sameCell _ _ (by by_cases q : j=0; exact Or.inl q;exact Or.inr (r j (by omega) b e))

theorem neighbours (a : 0<t) (l : t+1<m) (b : Bool) :
    Edge (D.seg m (t+1) b) (D.seg m t b) ((h+1)*m) := by
  apply D.changeCell _ _ a (by omega)
  · simp [run,show t+1≠m by omega]
  · simp [run,show t+1≠m by omega]
  intro j _ _ ne;unfold run;split
  · rfl
  simp;omega

theorem blockParity (a : 2≤i) (l : i<m) (s : W) :
    P (D.aux m s) ((h+1)*(i+1)) =
      (P (D.aux m s) ((h+1)*i) ^^ (true ^^ s i)) := by
  unfold aux
  rw [par (by omega) l,blk,if_neg (show i≠0 by omega),if_neg (show i≠1 by omega),altPar,D.ao]

theorem evenPrefix (a : 2≤t) (l : t<m) (s : W) (e : ∀ i, 0<i → i<t → s i=false) :
    P (D.aux m s) ((h+1)*t)=decide (t%2=0) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t=2
    · subst t;rw [D.firstParity s (by omega),e _ (by omega) (by omega)];rfl
    cases t with
    | zero => omega
    | succ t =>
      rw [D.blockParity (by omega) (by omega),ih t (by omega) (by omega) (by omega)
        (fun i p q => e _ p (by omega)),e _ (by omega) (by omega)]
      by_cases f : t%2=0
      · simp [f,show (t+1)%2≠0 by omega]
      simp [f,show (t+1)%2=0 by omega]

theorem runPar (a : 2≤t) (u : t≤i) (l : i<m) (b : Bool) :
    P (D.seg m t b) ((h+1)*i)=decide (t%2=0) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases q : t=i+1
    · subst t
      apply D.evenPrefix a l
      intro j _ r;simp [run,show j+1≠m by omega,show ¬ i+1≤j by omega]
    unfold seg
    rw [D.blockParity (by omega) (by omega)]
    change (P (D.seg m t b) _ ^^ _) = _
    rw [ih (by omega) (by omega)]
    simp [run,show i+1≠m by omega,show t≤i by omega]

theorem B0Parity (size : 2≤i) (even : i%2=0) :
    P (D.seg (i+1) (i-1) false) ((h+1)*i) = false := by
  by_cases h : i=2
  · subst i;unfold seg;rw [D.firstParity _ (by omega)];rfl
  cases i with
  | zero => omega
  | succ t =>
    simp only [Nat.succ_sub_one]
    unfold seg
    rw [D.blockParity (by omega) (by omega)]
    rw [D.evenPrefix (by omega) (by omega) _ (by intro j _ lj;simp [run,show ¬ t≤j by omega])]
    simp [run,show t%2≠0 by omega]
end Data
end DD.Blocks

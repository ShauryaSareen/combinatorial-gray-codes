import CutsAt
namespace DD.Blocks.Data
variable {h m i j : Nat} (D : Data h)
def finalMask (m : Nat) (b : Bool) : W := fun i => if i=0 then false else if i=m then b else true
def tailW (m : Nat) (b : Bool) := D.term (m+1) (finalMask m b)

theorem lastBlock (m i : Nat) (b : Bool) (l : i≤m) :
    EqP (R (D.tailW m b) ((h+1)*i)) (alt h D.A (finalMask m b i)) (h+1) :=
  cell (fun j => alt h D.A (finalMask m b j)) (Nat.succ_pos _) (by omega)

theorem tfirst (m : Nat) (b : Bool) : EqP (D.tailW m b) D.A (h+1) := by
  simpa [finalMask,alt] using D.lastBlock m 0 b (by omega)

theorem tBig (size : 2≤m) (b : Bool) : Big (D.tailW m b) := by
  apply terminalCanonical D.prim D.big D.ao D.odd (show 3≤m+1 by omega)
    (show Per (D.tailW m b) _ by unfold tailW term;exact periodic _) (D.tfirst m b)
  intro a p l
  have f := D.lastBlock m a b (by omega)
  by_cases e : a=m
  · cases b
    · exact Or.inr ⟨by omega,by simpa [finalMask,show a≠0 by omega,e,show m≠0 by omega,alt] using f⟩
    left;simpa [finalMask,show a≠0 by omega,alt] using f
  left;simpa [finalMask,show a≠0 by omega,e,alt] using f

theorem tPar (size : 2≤m) (b : Bool) :
    P (D.tailW m b) ((h+1)*(m+1))=b := by
  have q : ∀ i, 0<i → i≤m → P (D.tailW m b) ((h+1)*i)=true := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ l
      by_cases a : i=0
      · rw [a,Nat.mul_one,(D.tfirst m b).par,D.ao]
      rw [Nat.mul_succ,pa,ih (by omega) (by omega),(D.lastBlock m i b (by omega)).par,altPar,D.ao]
      simp [finalMask,a,show i≠m by omega]
  rw [Nat.mul_succ,pa,q m (by omega) (by omega),(D.lastBlock m m b (by omega)).par,altPar,D.ao]
  simp [finalMask,show m≠0 by omega]

theorem tCut (size : 2≤m) :
    OriginalNext ((h+1)*(m+1)) (D.tailW m true) (D.tailW m false) := by
  have E : (h+1)*(m+1)=(h+1)*m+h+1 := by rw [Nat.mul_succ, Nat.add_assoc]
  have p := D.tPar size true
  have q := D.tPar size false
  have r : ∀ b, Per (D.tailW m b) ((h+1)*(m+1)) := by intro b;unfold tailW term;exact periodic _
  rw [E] at p q r ⊢
  apply rawNext (r _) (r _) (D.tBig size _) (D.tBig size _) _ p q
  unfold tailW term
  apply before (d:=h+1) (t:=h) (Nat.succ_pos _) (show m<m+1 by omega) _ (by omega)
  · intro i l
    simp [finalMask,show i≠m by omega,erefl]
  exact (altPre _).sym.tr (altPre _)

theorem tAhead (size : 2≤m) : D.A ≺ D.tailW m false := by
  have p : EqP (R (D.tailW m false) (h+1)) (flip D.A (h+1) h) (h+1) := by
    simpa [alt,finalMask,show (1:Nat)≠m by omega] using D.lastBlock m 1 false (by omega)
  have e : First (flip D.A (h+1) h) D.A h :=
    ⟨(flipP _ (by omega)).sym,by simp [flipAt _ (show h<h+1 by omega)],by
      have z := altPar (x:=D.A) (h:=h) true;rw [D.ao] at z;exact z⟩
  apply (D.tfirst m false).down ((D.tfirst _ _).par.trans D.ao)
  rw [show R D.A (h+1)=D.A from D.prim.2.1]
  exact ⟨h,e.move p.sym (erefl _ _)⟩

theorem auxAhead (size : 2≤m) (s : W) : D.tailW m true ≺ D.aux (m+1) s := by
  have G := D.init s (show 0<m+1 by omega)
  have F := D.tfirst m true
  have H := D.seq s (show 1<m+1 by omega)
  have T := D.lastBlock m 1 true (by omega)
  simp only [Nat.mul_one,blk,if_neg (show (1:Nat)≠0 by omega),if_true] at H
  simp only [Nat.mul_one,finalMask,if_neg (show (1:Nat)≠0 by omega),ite_self] at T
  have low : ∀ {x y : W}, value x (h+1)<value y (h+1) → x ≺ y := by
    intro x y u
    rcases total x y with v|v
    · exact v.strict (by intro eq;rw [eq] at u;omega)
    exact False.elim (Nat.not_lt_of_ge (by
      by_cases w : y=x
      · rw [w];exact Nat.le_refl _
      exact aheadVal (v.strict w) _) u)
  rcases D.kind with ⟨a,_,_,_⟩|⟨e,top,t⟩
  · apply low
    rw [F.value_eq,G.value_eq]
    exact (rank_lt a.py a.px a.pos).mpr a.lt
  rw [e] at G
  apply (G.tr F.sym).down (G.par.trans D.ao)
  apply low
  rw [H.value_eq,T.value_eq]
  have hi := D.long
  have p := (D.Hspecial t).2.1
  rw [top _ (by omega) (by omega)] at p
  have q := altPre (h:=h) (x:=D.H) (s 1)
  have r := altPre (h:=h) (x:=D.A) true
  generalize expr : alt h D.H (s 1)=x at *
  generalize exp : alt h D.A true=y at *
  rw [show h+1=h-1+2 by omega]
  apply specialLow
  · intro i a l;rw [←(r.sub (show i≤h by omega)).par];exact top i a (by omega)
  rw [show h-1+1=h by omega,←q.par];cases g : P D.H h <;> simp_all

theorem tert (m : Nat) :
    OriginalNext ((h+1)*(m+1)) D.A (flip D.A (h+1) h) :=
  powerJump D.prim D.big D.ao (Nat.dvd_mul_right _ _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
end DD.Blocks.Data

import Terminal
namespace DD.Blocks
variable {x y u v : W} {h m i j d : Nat}

theorem EdgeTransfer (a : EqP x u d) (b : EqP y v d) (e : Edge u v d) : Edge x y d := by
  obtain ⟨t,p,q,f⟩ := e
  exact ⟨t,p,by rw [a t p,b t p];exact q,fun l s t' => by rw [a l s,b l s];exact f l s t'⟩

theorem localEdge (p : 0<d) (l : i<m)
    (e : Edge (R x (d*i)) (R y (d*i)) d)
    (same : ∀ a, a<m → a≠i → EqP (R x (d*a)) (R y (d*a)) d) : Edge x y (d*m) := by
  obtain ⟨b,c,f,g⟩ := e
  have H := Nat.mul_le_mul_left d l
  rw [Nat.mul_succ] at H
  refine ⟨d*i+b,by omega,f,?_⟩
  intro a ha ne
  have F : d*(a/d)+a%d=a := by rw [Nat.add_comm];exact Nat.mod_add_div _ _
  have T := Nat.mod_lt a p
  by_cases y' : a/d=i
  · rw [y'] at F
    simpa only [R,F] using g (a%d) T (by omega)
  simpa only [R,F] using same (a/d) ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm])) y' (a%d) T

theorem introPar (p : Per x d) (a : Nat) : R x (d*a)=x := p.extend (Nat.dvd_mul_right _ _)

namespace Data
variable (D : Data h)
theorem pairChange (size : 2≤m) (s : W) (s1 : s 1=false)
    (a : EqP y D.A (h+1)) (b : EqP (R y (h+1)) D.A (h+1))
    (other : ∀ i, 2≤i → i≤m →
     EqP (R y ((h+1)*i)) (alt h D.A (s i)) (h+1)) :
    Edge (D.aux (m+1) s) y ((h+1)*(m+1)) := by
  have T : ∀ i, i<m+1 → 2≤i →
      EqP (R (D.aux (m+1) s) ((h+1)*i)) (R y ((h+1)*i)) (h+1) := by
    intro i l w
    have z := D.seq s l
    rw [blk,if_neg (by omega),if_neg (by omega)] at z
    exact z.tr (other i w (by omega)).sym
  have V := D.seq s (show 1<m+1 by omega)
  simp [blk,s1,alt] at V
  have U := D.init s (show 0<m+1 by omega)
  rcases D.kind with ⟨_,e,_,f⟩|⟨g,_,f⟩
  · apply localEdge (Nat.succ_pos _) (show 0<m+1 by omega)
    · rw [Nat.mul_zero,r0,r0];exact EdgeTransfer U a e
    intro i l ne
    by_cases q : i=1
    · rw [q,Nat.mul_one];rw [f] at V;exact V.tr b.sym
    exact T i l (by omega)
  apply localEdge (Nat.succ_pos _) (show 1<m+1 by omega)
  · rw [Nat.mul_one]
    apply EdgeTransfer V b
    have := D.long
    rw [f]
    exact ⟨h-1,by omega,by simp [flipAt _ (show h-1<h+1 by omega)],fun i l ne => flipEq _ l ne⟩
  intro i l ne
  by_cases q : i=0
  · rw [q,Nat.mul_zero,r0,r0];rw [g] at U;exact U.tr a.sym
  exact T i l (by omega)

theorem openLink (size : 2≤m) :
    Edge (D.seg (m+1) m false) D.A ((h+1)*(m+1)) := by
  apply D.pairChange size _ (by simp [run,show ¬m≤1 by omega])
    (erefl _ _) (by rw [show R D.A (h+1)=D.A from D.prim.2.1];exact erefl _ _)
  intro i _ u
  rw [introPar D.prim.2.1]
  have g : run (m+1) m false i=false := by unfold run;split; rfl;simp;omega
  rw [g];exact erefl _ _

theorem closeLink (size : 2≤m) :
    Edge (D.tailW m true) (flip D.A (h+1) h) ((h+1)*(m+1)) := by
  have p : Per (flip D.A (h+1) h) (h+1) := loopPer _ _
  apply localEdge (Nat.succ_pos _) (show 0<m+1 by omega)
  · rw [Nat.mul_zero,r0,r0]
    exact EdgeTransfer (D.tfirst m true) (erefl _ _) (altEdge (h:=h) (x:=D.A))
  intro i l ne
  rw [introPar p]
  simpa [finalMask,ne,alt] using D.lastBlock m i true (by omega)

theorem longLink (size : 4≤m) :
    Edge (D.seg (m+1) 2 true) (R (D.tailW m false) ((h+1)*m)) ((h+1)*(m+1)) := by
  have p : Per (D.tailW m false) ((h+1)*(m+1)) := by unfold tailW term;exact periodic _
  apply D.pairChange (by omega) _ (by simp [run,show m≠1 by omega])
  · simpa [finalMask,alt,show m≠0 by omega] using D.lastBlock m m false (by omega)
  · rw [rr,←Nat.mul_succ,show R (D.tailW m false) ((h+1)*m.succ)=D.tailW m false from p]
    exact D.tfirst _ _
  intro i l u
  rw [rr,←Nat.mul_add,show m+i=(m+1)+(i-1) by omega,Nat.mul_add,p.add]
  have g : run (m+1) 2 true i=true := by simp [run,l]
  rw [g]
  simpa [finalMask,show i-1≠0 by omega,show i-1≠m by omega] using D.lastBlock m (i-1) false (by omega)

theorem shortLink : Edge (D.seg 3 1 false) (D.tailW 2 false) ((h+1)*3) := by
  let x := D.seg 3 1 false
  let y := D.tailW 2 false
  have third : EqP (R x ((h+1)*2)) (R y ((h+1)*2)) (h+1) :=
    (D.topCell (by decide : 2≤2) 1 false).tr (D.lastBlock 2 2 false (by decide)).sym
  have second : EqP (R x (h+1)) (alt h D.H true) (h+1) := by
    simpa [blk,run] using D.seq (run 3 1 false) (by decide : 1<3)
  have B : EqP (R y (h+1)) (alt h D.A true) (h+1) := by
    simpa [finalMask] using D.lastBlock 2 1 false (by decide)
  have a : EqP x D.G (h+1) := D.init _ (by decide : 0<3)
  have b := D.tfirst 2 false
  change Edge x y _
  rcases D.kind with ⟨_,e,_,H⟩|⟨G,_,H⟩
  · apply localEdge (Nat.succ_pos _) (by decide : 0<3)
    · rw [Nat.mul_zero,r0,r0];exact EdgeTransfer a b e
    intro i l ne
    by_cases t : i=2
    · rwa [t]
    rw [show i=1 by omega,Nat.mul_one];rw [H] at second;exact second.tr B.sym
  apply localEdge (Nat.succ_pos _) (by decide : 1<3)
  · rw [Nat.mul_one]
    apply EdgeTransfer second B
    have := D.long
    rw [H];simp only [alt,if_true]
    refine ⟨h-1,by omega,?_,?_⟩
    · rw [flipEq _ (by omega : h-1<h+1) (by omega : h-1≠h),flipEq D.A (by omega : h-1<h+1) (by omega : h-1≠h),flipAt _ (by omega)]
      simp
    intro i l ne
    by_cases v : i=h
    · rw [v,flipAt _ (by omega),flipAt _ (by omega),flipEq _ (by omega) (by omega)]
    rw [flipEq _ l v,flipEq D.A l v,flipEq _ l ne]
  intro i l ne
  by_cases t : i=2
  · rwa [t]
  rw [show i=0 by omega,Nat.mul_zero,r0,r0];rw [G] at a;exact a.tr b.sym
end Data
end DD.Blocks

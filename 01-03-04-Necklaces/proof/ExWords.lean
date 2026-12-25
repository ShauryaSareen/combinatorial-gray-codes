import Ring
/-! The exceptional words: canonicity, avoidance of every repair zone that does not belong to the root of
length n/3, and the four adjacencies of the unrepaired list. n=(x+1)*(2+1)=3(x+1), x even, x≥6. -/
namespace Opus05
open DD DD.Blocks DD.Blocks.Repair Opus01 Board4
variable {x : Nat} {w z : W}

theorem Blk.third {p q r : W} {D : Data x} (b : Blk x w p q r) : EqP (R w ((x+1)*2)) r (x+1) := by
  have := D
  have h := b.b2
  rwa [←Nat.mul_two] at h

/-- the general test: the only zone that can contain `w` is that of the root itself -/
theorem clear_of {D : Data x} (h : 6≤x)
    (bw : Big w) (pw : Per w ((x+1)*(2+1))) (w0 : w 0=true) (w2 : w 2=true)
    (low : ∀ d, 3≤d → 5*d≤3*(x+1) → w (d+1)=false → w (d+d+1)=true)
    (third : ∀ E : Data x, ∀ b, EqP (R w ((x+1)*2)) (alt x E.A b) (x+1) → E.A=D.A) :
    Clear (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl) w := by
  refine ⟨bw,pw,⟨0,w0⟩,?_⟩
  intro K kb zn
  obtain ⟨h',m,E,size,ev,len⟩ := K
  change E.Zone m w at zn
  have hl := E.long
  by_cases e : h'=x
  · subst e
    have m2 : m=2 := by
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0<h'+1) len
      omega
    subst m2
    apply kb
    have : ∃ b, EqP (R w ((h'+1)*2)) (alt h' E.A b) (h'+1) := by
      rcases (zone_iff E size ev bw pw).mp zn with t|⟨_,_,_,t⟩|⟨t,_⟩
      · exact t 2 (by omega)
      · exact ⟨false,t⟩
      omega
    obtain ⟨b,g⟩ := this
    unfold Job.before
    exact congrArg (tag _) (third E b g)
  have m4 : 4≤m := by
    apply Classical.byContradiction;intro q
    have : m=2 := by omega
    subst this
    omega
  have big := size5 (h'+1) m4
  rw [←len] at big
  have pw' : Per w ((h'+1)*(m+1)) := len ▸ pw
  rcases zone_fine E size ev bw pw' zn with r|s
  · have := low (h'+1) (by omega) (by omega) r.second.2
    rw [r.third.2] at this;contradiction
  have := s.zeros 2 (by omega) (by omega)
  rw [w2] at this;contradiction

/-- equality of a root with ours from one block -/
theorem rootEq (D E : Data x) (e : EqP E.A D.A x) : E.A=D.A := by
  apply EqP.all (n:=x+1) _ E.prim.2.1 D.prim.2.1 (by omega)
  apply e.ext
  have a := E.ao
  have b := D.ao
  rw [P] at a b
  rw [e.par] at a
  revert a b
  cases P D.A x <;> cases E.A x <;> cases D.A x <;> decide

theorem clearBlk {D : Data x} (ρ : Ring x D) {p q : W} {c b' : Bool} (bw : Big w)
    (hp : p=lC x ∨ ∃ a, p=lA x a) (hq : q=lA x b') (b : Blk x w p q (lA x c)) :
    Clear (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl) w := by
  have h := ρ.six
  have ev := ρ.even
  subst hq
  refine clear_of h bw b.per ?_ ?_ ?_ ?_
  · rw [b.at (by omega),if_pos (by omega)]
    rcases hp with rfl|⟨a,rfl⟩ <;> simp [lC,lA] <;> omega
  · rw [b.at (by omega),if_pos (by omega)]
    rcases hp with rfl|⟨a,rfl⟩ <;> simp [lC,lA] <;> omega
  · intro d d3 d5
    rw [b.at (i:=d+1) (by omega),b.at (i:=d+d+1) (by omega),if_pos (show d+1<x+1 by omega)]
    intro z
    have : d+1=x-2 := by
      rcases hp with rfl|⟨a,rfl⟩ <;> simp only [lC,lA,decide_eq_false_iff_not] at z <;> omega
    rw [if_neg (by omega),if_pos (by omega)]
    exact decide_eq_true (by omega)
  intro E b0 g
  apply rootEq
  have := (g.sym.tr (b.third (D:=D))).tr (ρ.A c).sym
  exact ((altPre b0).tr (this.sub (by omega))).tr (altPre c).sym

/-! ### the deleted word of weight n-2 -/
theorem top_at (h : 6≤x) {i : Nat} (l : i<(x+1)*(2+1)) :
    cz ((x+1)*(2+1)) (wTop x) i=decide (i≠1 ∧ i≠x+2) := by
  apply Bool.eq_iff_iff.mpr
  rw [cz_ones l,decide_eq_true_iff]
  simp only [wTop,ones,or_false]
  omega
theorem bbb_at (h : 6≤x) {i : Nat} (l : i<(x+1)*(2+1)) :
    cz ((x+1)*(2+1)) (wBBB x) i=decide (i≠1 ∧ i≠x+2 ∧ i≠2*x+3) := by
  apply Bool.eq_iff_iff.mpr
  rw [cz_ones l,decide_eq_true_iff]
  simp only [wBBB,ones,or_false]
  omega

theorem oneRun {k : Nat} (w0 : w 0=true) (w1 : w 1=false) (o : ∀ i, 2≤i → i<k → w i=true) :
    ∀ j, 2+j≤k → P w (2+j)=decide (j%2=0) := fun j l => flatPar w0 w1 j (fun i li => o _ (by omega) (by omega))

theorem topBig (h : 6≤x) (ev : x%2=0) : Big (cz ((x+1)*(2+1)) (wTop x)) := by
  apply bigOf (cz_per _ _) (Nat.mul_pos (by omega) (by omega))
  · constructor <;> rw [top_at h (by omega)] <;> simp <;> omega
  intro i i0 il t
  obtain ⟨_,t⟩ := t
  have ix : i=x+1 := by
    by_cases g : i+1<(x+1)*(2+1)
    · rw [top_at h g] at t
      simp at t;omega
    have e : i+1=(x+1)*(2+1)+0 := by omega
    rw [e,Nat.add_comm,(cz_per _ _).atAdd,cz_head] at t;contradiction
  subst ix
  refine ⟨x+2,?_,?_,?_⟩
  · intro j l
    rw [R,top_at h (by omega),top_at h (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rw [R,top_at h (by omega),top_at h (by omega)]
    simp;omega
  rw [P,show x+2=2+x by omega,oneRun (k:=x+2) (cz_head _) (by rw [top_at h (by omega)];simp)
    (fun i _ _ => by rw [top_at h (by omega)];exact decide_eq_true (by omega)) x (by omega),top_at h (by omega),
    decide_eq_true ev,decide_eq_false (by omega)]
  rfl

theorem topClear {D : Data x} (ρ : Ring x D) :
    Clear (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl) (cz ((x+1)*(2+1)) (wTop x)) := by
  have h := ρ.six
  refine clear_of h (topBig h ρ.even) (cz_per _ _) (cz_head _) ?_ ?_ ?_
  · rw [top_at h (by omega)];exact decide_eq_true (by omega)
  · intro d _ _ z
    rw [top_at h (by omega)] at z
    simp at z;omega
  intro E b g
  have t := (tenAlt E b).2
  rw [Nat.zero_add,←g 1 (by omega),R,top_at h (by omega)] at t
  simp at t;omega

/-- In a canonical word beginning `1 0 1^x`, a cyclic gap between zeros that is at most x is even. -/
theorem gapEven (bz : Big z) (z0 : z 0=true) (z1 : z 1=false)
    (o : ∀ i, 2≤i → i<x+2 → z i=true) {p g : Nat} (pp : z (p+1)=true) (zp : z (p+2)=false)
    (run : ∀ i, 0<i → i<g → z (p+2+i)=true) (zg : z (p+2+g)=false) (g0 : 0<g) (gx : g≤x) : g%2=0 := by
  apply Classical.byContradiction;intro odd
  apply bz (p+1)
  refine ⟨g+1,?_,?_,?_⟩
  · intro j l
    rw [R]
    by_cases a : j=0
    · subst a;rw [z0,Nat.add_zero,pp]
    by_cases b : j=1
    · subst b;rw [z1,zp]
    rw [o j (by omega) (by omega),show p+1+j=p+2+(j-1) by omega,run _ (by omega) (by omega)]
  · rw [R,o _ (by omega) (by omega),show p+1+(g+1)=p+2+g by omega,zg];decide
  rw [show g+1+1=2+g by omega,oneRun z0 z1 o g (by omega)]
  exact decide_eq_false odd

/-- `1 0 1^x 0 1^x …`: a later zero in odd position forces the cube -/
theorem cubeOnly (h : 6≤x) (ev : x%2=0) (bz : Big z) (pz : Per z ((x+1)*(2+1)))
    (pre : ∀ i, i<2*x+3 → z i=decide (i≠1 ∧ i≠x+2)) {j : Nat} (j0 : 2*x+3≤j) (jn : j<(x+1)*(2+1))
    (jo : j%2=1) (zj : z j=false) (jp : z (j-1)=true) : z=cz ((x+1)*(2+1)) (wBBB x) := by
  have z0 : z 0=true := by rw [pre _ (by omega)];exact decide_eq_true (by omega)
  have z1 : z 1=false := by rw [pre _ (by omega)];simp
  have o : ∀ i, 2≤i → i<x+2 → z i=true := by
    intro i a b;rw [pre _ (by omega)];exact decide_eq_true (by omega)
  -- the last zero
  have last : ∀ k j, 2*x+3≤j → j<(x+1)*(2+1) → (x+1)*(2+1)-j≤k → j%2=1 → z j=false → z (j-1)=true →
      j=2*x+3 ∧ ∀ i, j<i → i<(x+1)*(2+1) → z i=true := by
    intro k
    induction k with
    | zero => intro j a b c;omega
    | succ k ih =>
      intro j a b c jo zj jp
      by_cases ex : ∃ i, j<i ∧ i<(x+1)*(2+1) ∧ z i=false
      · -- nearest later zero
        have near : ∃ g, 0<g ∧ j+g<(x+1)*(2+1) ∧ z (j+g)=false ∧ ∀ i, 0<i → i<g → z (j+i)=true := by
          obtain ⟨i,i1,i2,i3⟩ := ex
          have key : ∀ g, 0<g → j+g<(x+1)*(2+1) → z (j+g)=false →
              ∃ g, 0<g ∧ j+g<(x+1)*(2+1) ∧ z (j+g)=false ∧ ∀ i, 0<i → i<g → z (j+i)=true := by
            intro g
            induction g using Nat.strongRecOn with
            | ind g ig =>
              intro a b c
              by_cases q : ∃ i, 0<i ∧ i<g ∧ z (j+i)=false
              · obtain ⟨i,u,v,t⟩ := q;exact ig i v u (by omega) t
              refine ⟨g,a,b,c,fun i u v => ?_⟩
              cases t : z (j+i) with
              | true => rfl
              | false => exact absurd ⟨i,u,v,t⟩ q
          exact key (i-j) (by omega) (by omega) (by rwa [Nat.add_sub_of_le (by omega)])
        obtain ⟨g,g0,gn,gz,run⟩ := near
        have e := gapEven bz z0 z1 o (p:=j-2) (g:=g) (by rwa [show j-2+1=j-1 by omega])
          (by rwa [show j-2+2=j by omega]) (by rwa [show j-2+2=j by omega]) (by rwa [show j-2+2=j by omega]) g0 (by omega)
        have := ih (j+g) (by omega) gn (by omega) (by omega) gz (by
          have := run (g-1) (by omega) (by omega)
          rwa [show j+(g-1)=j+g-1 by omega] at this)
        omega
      have all : ∀ i, j<i → i<(x+1)*(2+1) → z i=true := by
        intro i a b
        cases t : z i with
        | true => rfl
        | false => exact absurd ⟨i,a,b,t⟩ ex
      refine ⟨?_,all⟩
      apply Classical.byContradiction;intro ne
      have wrap : ∀ i, z ((x+1)*(2+1)+i)=z i := by
        intro i;exact pz.atAdd i
      have := gapEven bz z0 z1 o (p:=j-2) (g:=(x+1)*(2+1)+1-j) (by rwa [show j-2+1=j-1 by omega])
        (by rwa [show j-2+2=j by omega]) (by
          intro i u v
          rw [show j-2+2+i=j+i by omega]
          by_cases c : j+i<(x+1)*(2+1)
          · exact all _ (by omega) c
          rw [show j+i=(x+1)*(2+1)+0 by omega,wrap];exact z0)
        (by rw [show j-2+2+((x+1)*(2+1)+1-j)=(x+1)*(2+1)+1 by omega,wrap];exact z1) (by omega) (by omega)
      omega
  obtain ⟨e,all⟩ := last _ j j0 jn (Nat.le_refl _) jo zj jp
  subst e
  apply EqP.all _ pz (cz_per _ _) (Nat.mul_pos (by omega) (by omega))
  intro i l
  rw [bbb_at h l]
  by_cases a : i<2*x+3
  · rw [pre i a];exact decide_eq_decide.mpr (by omega)
  by_cases b : i=2*x+3
  · subst b;rw [zj];simp
  rw [all i (by omega) l];exact (decide_eq_true (by omega)).symm

/-- the unrepaired list goes from the cube directly to the word of weight n-2 -/
theorem nextTop {D : Data x} (ρ : Ring x D) :
    OriginalNext ((x+1)*(2+1)) (cz ((x+1)*(2+1)) (wBBB x)) (cz ((x+1)*(2+1)) (wTop x)) := by
  have h := ρ.six
  have ev := ρ.even
  have hn : 0<(x+1)*(2+1) := Nat.mul_pos (by omega) (by omega)
  have pre : EqP (cz ((x+1)*(2+1)) (wTop x)) (cz ((x+1)*(2+1)) (wBBB x)) (2*x+3) := by
    intro i l
    rw [top_at h (by omega),bbb_at h (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have par0 : P (cz ((x+1)*(2+1)) (wTop x)) (x+3)=true := by
    rw [P,show x+2=2+x by omega,oneRun (k:=x+2) (cz_head _) (by rw [top_at h (by omega)];simp)
      (fun i _ _ => by rw [top_at h (by omega)];exact decide_eq_true (by omega)) x (by omega),top_at h (by omega),
      decide_eq_true ev,decide_eq_false (by omega)]
    rfl
  have parTop : ∀ j, x+3+j≤(x+1)*(2+1) → P (cz ((x+1)*(2+1)) (wTop x)) (x+3+j)=decide (j%2=0) := by
    intro j
    induction j with
    | zero => intro _;exact par0
    | succ j ih =>
      intro l
      rw [show x+3+(j+1)=x+3+j+1 by omega,P,ih (by omega),top_at h (by omega),
        decide_eq_true (show x+3+j≠1 ∧ x+3+j≠x+2 by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with c|c
      · rw [decide_eq_true c,decide_eq_false (by omega)];rfl
      rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  have bb : Big (cz ((x+1)*(2+1)) (wBBB x)) := by
    rw [(czBBB h).eq (ρ.cube true)]
    exact (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl).jump.by'
  have lt : cz ((x+1)*(2+1)) (wTop x) ≺ cz ((x+1)*(2+1)) (wBBB x) := by
    refine ⟨2*x+3,pre,?_,?_⟩
    · rw [top_at h (by omega),bbb_at h (by omega),decide_eq_true (by omega),decide_eq_false (by omega)];decide
    rw [show 2*x+3+1=x+3+(x+1) by omega,parTop _ (by omega)]
    exact decide_eq_false (by omega)
  refine ⟨hn,cz_per _ _,cz_per _ _,bb,topBig h ev,lt,?_⟩
  intro z pz bz lo hi
  have pz' : EqP (cz ((x+1)*(2+1)) (wTop x)) z (2*x+3) := interval lo.le hi.le pre
  have pr : ∀ i, i<2*x+3 → z i=decide (i≠1 ∧ i≠x+2) := fun i l => by
    rw [←pz' i l,top_at h (by omega)]
  have fin : ∀ j, 2*x+3≤j → j<(x+1)*(2+1) → j%2=1 → z j=false → z (j-1)=true → False := by
    intro j a b c d e
    have := cubeOnly h ev bz pz pr a b c d e
    rw [this] at hi;exact irr _ hi
  cases c : z (2*x+3) with
  | false =>
    exact fin _ (Nat.le_refl _) (by omega) (by omega) c (by
      rw [show 2*x+3-1=2*x+2 by omega,pr _ (by omega)];exact decide_eq_true (by omega))
  | true =>
    obtain ⟨j,F⟩ := lo
    have jl : 2*x+3<j := by
      apply Classical.byContradiction;intro g
      by_cases e : j=2*x+3
      · subst e
        apply F.ne
        rw [c,top_at h (by omega)];exact decide_eq_true (by omega)
      exact F.ne (pz' j (by omega))
    have jn : j<(x+1)*(2+1) := by
      apply Classical.byContradiction;intro g
      have := EqP.all (F.eq.sub (show (x+1)*(2+1)≤j by omega)) (cz_per _ _) pz hn
      exact F.ne (congrFun this j)
    have t := top_at h jn
    rw [decide_eq_true (by omega)] at t
    have ev' := F.even
    rw [show j+1=x+3+(j-x-2) by omega,parTop _ (by omega)] at ev'
    have ev' := of_decide_eq_false ev'
    refine fin j (by omega) jn (by omega) ?_ ?_
    · have := F.ne
      rw [t] at this
      revert this;cases z j <;> decide
    rw [←F.eq (j-1) (by omega),top_at h (by omega)]
    exact decide_eq_true (by omega)
end Opus05

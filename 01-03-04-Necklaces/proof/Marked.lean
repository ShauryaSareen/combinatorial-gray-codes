import Collision
namespace DD.Blocks
namespace Data
variable {h m t i : Nat} {w : W} (D : Data h)

theorem headA : D.A 0=true := D.big.head (by
  apply Classical.byContradiction
  intro N
  have f : ∀ k, P D.A k=false := by
    intro k;induction k with
    | zero => rfl
    | succ k ih =>
      have v : D.A k=false := Bool.eq_false_iff.mpr (fun p => N ⟨k,p⟩)
      rw [P,ih,v];rfl
  have := f (h+1);rw [D.ao] at this;contradiction)

theorem headAlt (b : Bool) : alt h D.A b 0=true :=
  ((altPre b) 0 (by have := D.long;omega)).symm.trans D.headA

theorem altRoot (b : Bool) : Root (alt h D.A b) (h+1) := by
  cases b
  · exact D.prim
  exact partnerPrimitive D.prim D.big D.ao D.odd

def Endpoint (m : Nat) (w : W) : Prop :=
  (∃ b, w=alt h D.A b) ∨ (∃ b, w=D.tailW m b) ∨
    ∃ t b, (2≤t ∨ m=2) ∧ w=D.seg (m+1) t b

theorem earlierSignature (size : 4≤m) (endpt : D.Endpoint m w) :
    ∃ s, Earlier w D.A h (m+1) s := by
  have hi := D.long
  have S := D.altRoot true
  rcases endpt with ⟨b,rfl⟩|⟨b,rfl⟩|⟨t,b,u,rfl⟩
  · have p := (D.altRoot b).2.1
    refine ⟨fun _ => b,D.prim,S,?_,Or.inl ?_,?_,fun _ _ _ _ _ e => e⟩
    · simpa only [Nat.add_zero] using (p.atAdd 0).trans (D.headAlt b)
    · rw [show R (alt h D.A b) (h+1)=_ from p];exact erefl _ _
    intro i _ _;rw [introPar p];exact erefl _ _
  · have q := D.lastBlock m 1 b (by omega)
    rw [Nat.mul_one] at q
    refine ⟨finalMask m b,D.prim,S,?_,Or.inl q,fun a _ l => D.lastBlock m a b (by omega),?_⟩
    · simpa [R] using (q 0 (by omega)).trans (D.headAlt _)
    intro a c l e g _
    simp [finalMask,show c≠0 by omega,show c≠m by omega]
  have q := D.seq (run (m+1) t b) (show 1<m+1 by omega)
  have r : run (m+1) t b 1=false := by simp [run,show m≠1 by omega,show ¬t≤1 by omega]
  simp only [Nat.mul_one,blk,if_neg (show (1:Nat)≠0 by omega),if_true,r] at q
  change EqP (R (D.seg (m+1) t b) (h+1)) D.H (h+1) at q
  refine ⟨run (m+1) t b,D.prim,S,?_,?_,?_,?_⟩
  · have z : D.H 0=D.A 0 := by
      rcases D.kind with a|a
      · rw [a.2.2.2]
      exact (D.Hspecial a.2.2).1
    simpa [R] using (q 0 (by omega)).trans (z.trans D.headA)
  · rcases D.kind with a|a
    · left;rw [r];rw [a.2.2.2] at q;exact q
    right
    intro i l g e
    rw [q i g,a.2.2,flipEq _ g (by have := D.odd;omega)]
    have v := a.2.1 (i+1) (by omega) (by omega)
    rw [P,a.2.1 i l (by omega)] at v
    cases c : D.A i <;> simp_all
  · intro a v l
    have z := D.seq (run (m+1) t b) l
    rw [blk,if_neg (by omega),if_neg (by omega)] at z;exact z
  intro a c _ e p
  simp [run,show a≠m by omega,show c≠m by omega];omega

theorem laterOf (size : 2≤m) (a : ∀ i, 0<i → i≤m →
    ∃ b, EqP (R w ((h+1)*i)) (alt h D.A b) (h+1)) : Later w (h+1) := by
  obtain ⟨b,p⟩ := a 1 (by omega) (by omega)
  obtain ⟨c,q⟩ := a 2 (by omega) (by omega)
  rw [Nat.mul_one] at p
  rw [Nat.mul_two] at q
  refine ⟨?_,?_,_,D.altRoot b,p⟩
  · simpa [R] using (p 0 (by omega)).trans (D.headAlt b)
  exact ((p.sub (by omega)).tr (altPre b).sym).tr ((altPre c).tr (q.sub (by omega)).sym)

theorem tailRest (m : Nat) :
    EqP (R (D.tailW m true) (h+1)) (flip D.A (h+1) h) ((h+1)*m) := by
  intro i l
  let t := i/(h+1)
  have z : t<m := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm])
  have e := D.lastBlock m (t+1) true (by omega : t+1≤m) (i%(h+1)) (Nat.mod_lt _ (Nat.succ_pos _))
  have a : (h+1)*(t+1)+i%(h+1)=h+1+i := by
    rw [Nat.mul_succ,Nat.add_comm ((h+1)*t),Nat.add_assoc,Nat.add_comm ((h+1)*t)]
    rw [show i%(h+1)+(h+1)*t=i from Nat.mod_add_div _ _]
  rw [R,a,show finalMask m true (t+1)=true by simp [finalMask]] at e
  have p : Per (flip D.A (h+1) h) (h+1) := loopPer _ _
  exact e.trans (p.bit _)

theorem termSignature (size : 2≤m) (bw : Big w) (pw : Per w ((h+1)*(m+1)))
    (lo : flip D.A (h+1) h ≼ w) (hi : w ≼ D.tailW m true) : Later w (h+1) := by
  have e := D.tert m
  have t := terminalSupport e D.prim.2.1 (loopPer _ _) (flipP _ (by omega)) D.ao
    (by have p := altPar (x:=D.A) (h:=h) true;rw [D.ao] at p;exact p)
    (by omega) (D.tfirst m true) (D.tailRest m) bw pw lo hi
  apply D.laterOf size
  intro i _ p
  rcases t i (by omega) with f|f
  · exact ⟨false,f⟩
  exact ⟨true,f⟩
end Data
end DD.Blocks

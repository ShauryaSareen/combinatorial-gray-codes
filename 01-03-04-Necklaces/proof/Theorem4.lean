import Join4
/-! The two root pieces are joined, the exceptional piece is entered through ABA, and r = 3 follows. -/
open DD Flux
open DD.Blocks (tag Safe At)
open Opus03 (Valid strm tagL better)
open Attach (Via)
namespace Board4
variable {n mm : Nat} {hn : 0<n} {Q P : List (Word n)} {k : Nat×Nat} {p x y X Y : Z}

theorem band_of (h : X.sum=n) (a : 3≤odds X) (b : odds X+3≤n) : band 3 (zw n X) := by
  rw [band,weight_zw h]; omega
theorem add_cast {a b a' b' : Z} (h : (a,b)∈allAdds n) (e : a=a') (f : b=b') :
    Via (boardT n P) (zw n b') (zw n a') := by subst e f; exact (via_add h).rev

section
variable (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
include pr n17 o exc

/-- **The two roots `x⁺₁` and `σ` are joined.** -/
theorem roots_joined : Via (boardT n P) (zw n (xp n 1)) (zw n (sigma n)) := by
  have hm : m n = mm := by unfold m; omega
  have one := fun {A B : Z} (hA : Saf hn A) (hB : Saf hn B) => interval_one pr n17 o exc hA hB
  have F0 := fun t h => f_s0 n mm t hn n17 o h
  have cb : ∀ {z : Nat} {R : Z}, 1<z → ∀ x, 6≤x → n=3*(x+1) → (z::R)=wCAB x ∨ better true 0 (z::R) (wCAB x) := by
    intro z R h x _ _
    right; unfold better wCAB
    rw [show min (z::R).length [1,x-4,1,1,1,1,1,x-2,1,1,1,x].length-0=min R.length 11+1 by simp; omega,Opus03.loop]
    left; simp; omega
  -- G1
  have g1 : Via (boardT n P) (zw n [n-4,2,1,1]) (zw n [n-4,1,1,2]) := by
    refine one ((w_xp n mm 1 hn n17 o (by omega) (by omega)).cast (by zeq)) ((w_xm n mm 1 hn n17 o (by omega) (by omega)).cast (by zeq))
      (fun X a => a.g1) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have a1 : Via (boardT n P) (zw n [n-4,1,1,2]) (zw n [n-6,1,1,2,1,1]) := by
    have e : (cid n (2,1)).steps=lb [n-6,1,1,4]::run1 (mm-4) (fun t => [n-6-2*(t+1),1,1,4+2*(t+1)]) := by
      show t2one n=_
      unfold t2one run1; rw [hm,show mm-3=(mm-4)+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]; rfl
    refine add_cast (a:=clr [n-6,1,1,4]) (b:=xm n 1) (adds_mem (k:=(2,1)) o (mem_ids.mpr (.inr (.inr (.inl ⟨1,by omega,by omega,rfl⟩)))) ?_) (by simp [clr]) (by zeq)
    unfold Chain.adds; rw [e]; simp [Board4.adds,lb]; left; rfl
  have g2 : Via (boardT n P) (zw n [n-6,1,1,2,1,1]) (zw n [n-6,1,3,2]) := by
    refine one ((f_t2one n mm 0 hn n17 o (by omega)).lo.cast (by zeq)) ((w_xm n mm 3 hn n17 o (by omega) (by omega)).cast (by zeq))
      (fun X a => a.g2) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have l4 : Via (boardT n P) (zw n [n-6,1,3,2]) (zw n (xp n 4)) :=
    (xp_lam pr n17 o exc (c:=4) (by omega) (by omega)).rev
  have a2 : Via (boardT n P) (zw n (xp n 4)) (zw n [n-7,2,1,1,2,1]) := by
    have e : ∃ l, (cid n (1,4)).steps=lb [n-7,2,1,1,1,2]::l := by
      have e : (t1 n 4).steps=t1ev n 2 := by
        simp only [t1]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      have h : ∃ l, t1ev n 2=lb [n-3-2*2,2,1,1,2*2-3,2]::l := ⟨_,rfl⟩
      obtain ⟨l,h⟩ := h
      exact ⟨l,by show (t1 n 4).steps=_; rw [e,h,show n-3-2*2=n-7 by omega]⟩
    obtain ⟨l,e⟩ := e
    refine add_cast (a:=clr [n-7,2,1,1,1,2]) (b:=xp n 4) (adds_mem (k:=(1,4)) o (mem_ids.mpr (.inr (.inr (.inr ⟨4,by omega,by omega,rfl⟩)))) ?_) (by simp [clr]) rfl
    unfold Chain.adds; rw [e]; simp [Board4.adds,lb]; left; rfl
  have g3 : Via (boardT n P) (zw n [n-7,2,1,1,2,1]) (zw n [n-7,7]) := by
    refine one ((f_t1ev0 n mm 2 hn n17 o (by omega) (by omega)).lo.cast (by zeq)) ((F0 1 (by omega)).hi.cast (by zeq))
      (fun X a => a.g3) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have es : ∃ l, (cid n (0,0)).steps=lb [n-5,5]::lb [n-7,7]::lb [n-9,9]::l := by
    refine ⟨(List.range (mm-6)).map (fun i => lb [n-5-2*(3+i),5+2*(3+i)]),?_⟩
    show run1 (m n-3) _=_
    unfold run1; rw [hm,range_split 3 (mm-3) (by omega),List.map_append,List.map_map,show mm-3-3=mm-6 by omega]
    simp [List.range_succ]
    exact ⟨by rw [show n-5-2=n-7 by omega],by rw [show n-5-4=n-9 by omega]⟩
  have a3 : Via (boardT n P) (zw n [n-7,7]) (zw n [n-9,7,1,1]) := by
    obtain ⟨l,e⟩ := es
    refine add_cast (a:=clr [n-9,9]) (b:=[n-7,7]) (adds_mem (k:=(0,0)) o (mem_ids.mpr (.inl rfl)) ?_) (by simp [clr]) rfl
    unfold Chain.adds; rw [e]; simp [Board4.adds,lb]
  have g4 : Via (boardT n P) (zw n [n-9,7,1,1]) (zw n [n-9,3,1,2,1,2]) := by
    refine one ((F0 2 (by omega)).lo.cast (by zeq)) (w_sigb n mm hn n17 o)
      (fun X a => a.g4) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have sg := via_sw (P:=P) (sw_mem o).1
  have l5 : Via (boardT n P) (zw n [n-9,3,1,2,1,2]) (zw n [n-9,3,2,4]) := sg.2.2.2.rev.join sg.2.1
  have g5 : Via (boardT n P) (zw n [n-9,3,1,2,2,1]) (zw n [n-9,3,2,4]) := by
    refine one (f_s1b n mm hn n17 o).lo (w_sigd n mm hn n17 o)
      (fun X a => a.s3) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have a4 : Via (boardT n P) (zw n [n-6,3,1,2]) (zw n [n-9,3,1,2,2,1]) := by
    refine add_cast (a:=clr [n-9,3,1,2,1,2]) (b:=[n-6,3,1,2]) (adds_mem (k:=(0,1)) o (mem_ids.mpr (.inr (.inl rfl))) ?_) (by simp [clr]) rfl
    show _∈Board4.adds _ _ (s1 n).steps
    simp [Board4.adds,lb,s1]
  have g6 : Via (boardT n P) (zw n [n-6,2,1,1,1,1]) (zw n [n-6,3,1,2]) := by
    refine one (f_t1cA n mm hn n17 o).lo (f_s1a n mm hn n17 o).hi
      (fun X a => a.s2) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have a5 : Via (boardT n P) (zw n (xp n 3)) (zw n [n-6,2,1,1,1,1]) := by
    refine add_cast (a:=clr [n-6,2,1,3]) (b:=xp n 3) (adds_mem (k:=(1,3)) o (mem_ids.mpr (.inr (.inr (.inr ⟨3,by omega,by omega,rfl⟩)))) ?_) (by simp [clr]) rfl
    show _∈Board4.adds (xp n 3) _ (t1c n)
    simp [Board4.adds,lb,t1c]
  have l6 : Via (boardT n P) (zw n (xp n 3)) (zw n [n-5,1,2,2]) := xp_lam pr n17 o exc (c:=3) (by omega) (by omega)
  have g7 : Via (boardT n P) (zw n [n-5,3,1,1]) (zw n [n-5,1,2,2]) := by
    refine one ((F0 0 (by omega)).lo.cast (by zeq)) ((w_xm n mm 2 hn n17 o (by omega) (by omega)).cast (by zeq))
      (fun X a => a.s1) (by bt) (cb (by omega)) (band_of ?_ ?_ ?_) <;> simp [odds] <;> omega
  have a6 : Via (boardT n P) (zw n (sigma n)) (zw n [n-5,3,1,1]) := by
    obtain ⟨l,e⟩ := es
    refine add_cast (a:=clr [n-5,5]) (b:=sigma n) (adds_mem (k:=(0,0)) o (mem_ids.mpr (.inl rfl)) ?_) (by simp [clr]) rfl
    unfold Chain.adds; rw [e]; simp [Board4.adds,lb]; left; rfl
  have e1 : xp n 1=[n-4,2,1,1] := by zeq
  rw [e1]
  exact g1.join (a1.join (g2.join (l4.join (a2.join (g3.join (a3.join (g4.join (l5.join (g5.rev.join
    (a4.rev.join (g6.rev.join (a5.rev.join (l6.join (g7.rev.join a6.rev))))))))))))))

/-- **The exceptional piece.** `u0 … CAB, CAA, AAA, ABA` is one piece, and the board joins ABA to a word before `u0`. -/
theorem exceptional {h : Nat} (h1 : 3≤h) (h2 : n=6*h+3) {j : Nat} (J : At P j (zw n (u0 (2*h)))) :
    ∃ i w, i<j ∧ At P i w ∧ band 3 w ∧ Via (boardT n P) (zw n (u0 (2*h))) w := by
  have E := exc (2*h) (by omega)
  have exc' : Exc n P := fun x h => (exc x h).toExcTrace
  have F := facts_ok pr n17 o exc
  have f := f_t1spR n mm h hn n17 o h1 h2
  have C := saf_CAB (hn:=hn) n17 o h1 h2
  have R := sw_rsw (hn:=hn) exc' n17 o h1 h2
  have v1 : Via (boardT n P) (zw n (u0 (2*h))) (zw n (wCAB (2*h))) :=
    interval_one pr n17 o exc f.lo C (fun X a => a.ex (2*h) (by omega) (by omega) (by omega)) (by unfold wCAB u0; bt)
      (fun x _ e => .inl (by rw [show x=2*h by omega])) R.b.2.1
  have v2 : Via (boardT n P) (zw n (wCAB (2*h))) (zw n (wCAA (2*h))) := (via_sw (P:=P) ((sw_mem o).2.2.2 (2*h) (by omega))).1.rev
  have vA : Valid n (Opus05.wAAA (2*h)) := by unfold Opus05.wAAA; vv4
  have bA : band 3 (zw n (Opus05.wAAA (2*h))) := by
    refine band_of vA.sum ?_ ?_ <;> simp [Opus05.wAAA,odds] <;> omega
  have wA : weight (zw n (Opus05.wAAA (2*h)))%2=1 := by rw [weight_zw vA.sum]; simp [Opus05.wAAA,odds]; omega
  have ab := (add_ok pr exc' n17 o)
  have nc : ∀ u, (u,zw n (Opus05.wAAA (2*h)))∉cutArcs n := by
    intro u c
    obtain ⟨e,me,q⟩ := List.mem_map.mp c
    obtain ⟨_,q2⟩ := Prod.mk.inj q
    obtain ⟨k,p,st,_,_⟩ := cut_entry (hn:=hn) n17 o me
    have v := (W.Step.facts (x:=e.1) (y:=e.2) st n17).2.1
    have q2 := zw_inj hn v vA q2
    rcases st with st|⟨h',_,st,_⟩
    · exact cu_len st.cu (by rw [q2]; rfl)
    · rw [st.eq] at q2; simp [wCBA,Opus05.wAAA] at q2; omega
  have bB : band 3 (zw n (wABA (2*h))) ∧ weight (zw n (wABA (2*h)))%2=0 := by
    have v : Valid n (wABA (2*h)) := by unfold wABA; vv4
    constructor
    · refine band_of v.sum ?_ ?_ <;> simp [wABA,odds] <;> omega
    · rw [weight_zw v.sum]; simp [wABA,odds]; omega
  have v3 := via_edge (P:=P) (.inl E.l2) R.a.2 ⟨bA,wA⟩ (nc _)
  have v4 := (via_edge (P:=P) (.inr E.l3) bB ⟨bA,wA⟩ (nc _)).rev
  -- the cut ABA–CBA is on the board list; its addition
  have mc : (wABA (2*h),wCBA (2*h))∈allCuts n := by
    refine List.mem_flatMap.mpr ⟨cid n (1,2*h),?_,?_⟩
    · rw [chains_ids o]; exact List.mem_map.mpr ⟨_,mem_ids.mpr (.inr (.inr (.inr ⟨2*h,by omega,by omega,rfl⟩))),rfl⟩
    · show _∈(t1 n (2*h)).steps
      simp only [t1]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      rw [show 2*h/2=h by omega]; simp [t1sp]
  obtain ⟨k,p,st,m,s⟩ := cut_entry (hn:=hn) n17 o mc
  have ep : p=[3,2*h,1,2*h-2,1,1,1,2*h-2] := by
    rcases st with st|⟨h',_,st,ep⟩
    · exact absurd rfl (cu_len st.cu)
    · rw [ep,show h'=h by have := st.len; omega]
  have sp : Saf hn p := s.resolve_right (by rw [ep]; simp)
  have q := (add_ends F m).2
  obtain ⟨i,I⟩ := at_of q.1
  refine ⟨i,_,before pr sp f.lo (by rw [ep]; simp [better,Opus03.loop]) I J,I,q.2,?_⟩
  exact v1.join (v2.join (v3.join (v4.join (via_add m))))

/-- **Single component.** -/
theorem all_joined : ∀ (j : Nat) (v : Word n), At P j v → band 3 v → Via (boardT n P) v (zw n (sigma n)) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro v V b
    rcases descend pr n17 o exc V b with h|h|⟨h,h1,h2,h3⟩|⟨i,w,l,W,bw,z⟩
    · rw [h]; exact .stay _
    · rw [h]; exact roots_joined pr n17 o exc
    · subst h3
      obtain ⟨i,w,l,W,bw,z⟩ := exceptional pr n17 o exc h1 h2 V
      exact z.join (ih i l w W bw)
    · exact z.join (ih i l w W bw)

theorem linked : Dispatch.Linked (board n P hn) := by
  refine ⟨id,fun _ => 0,fun _ => True,zw n (sigma n),⟨fun x _ => .stay _,fun x _ => .inl trivial,?_⟩⟩
  intro x m _
  have : x∈P ∧ band 3 x := by
    rcases List.mem_append.mp m with m|m
    · exact ⟨(mem_A.mp m).1,(mem_A.mp m).2.1⟩
    · exact ⟨(mem_B.mp m).1,(mem_B.mp m).2.1⟩
  obtain ⟨j,J⟩ := at_of this.1
  exact all_joined pr n17 o exc j x J this.2
end

/-- **r = 3 for every odd `n ≥ 17`**, lengths divisible by three included. -/
theorem band_three {n : Nat} (hn : 0<n) (n17 : 17≤n) (odd : n%2=1) : BandCycle hn 3 := by
  obtain ⟨Q,P,pr,exc⟩ := path_exists hn n17 odd
  have o : n=2*(n/2)+1 := by omega
  exact Dispatch.finish _ (valid pr n17 o exc) (linked pr n17 o exc)
end Board4
#print axioms Board4.band_three

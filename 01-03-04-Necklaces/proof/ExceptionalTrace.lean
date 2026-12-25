import ExWords
/-! The exceptional repair on ONE path, for n=3(x+1), x even, x≥6. -/
namespace Opus05
open DD DD.Blocks DD.Blocks.Repair Opus01 Board4
variable {x : Nat} {w : W}

/-! ## List lemmas -/
section
variable {α : Type} {a b : α} {l m : List α}
theorem linkMem (h : Link a b l) : a∈l ∧ b∈l := by obtain ⟨u,v,rfl⟩ := h;simp

/-- a pair consecutive in `l++m` whose first member is in `m` lies in `m` -/
theorem linkRight (nd : (l++m).Nodup) (h : Link a b (l++m)) (am : a∈m) : Link a b m := by
  have d := (List.nodup_append.mp nd).2.2
  rcases splitLink h with A|A|⟨⟨s,B⟩,_⟩
  · exact absurd rfl (d a (linkMem A).1 a am)
  · exact A
  exact absurd rfl (d a (by rw [B];simp) a am)
theorem linkLeft (nd : (l++m).Nodup) (h : Link a b (l++m)) (bl : b∈l) : Link a b l := by
  have d := (List.nodup_append.mp nd).2.2
  rcases splitLink h with A|A|⟨_,⟨s,B⟩⟩
  · exact A
  · exact absurd rfl (d b bl b (linkMem A).2)
  exact absurd rfl (d b bl b (by rw [B];simp))
/-- `a` in the first list but not at its end -/
theorem linkHead (nd : (l++m).Nodup) (h : Link a b (l++m)) (al : a∈l) (e : ∃ s, l=s++[c]) (ne : a≠c) :
    Link a b l := by
  have d := (List.nodup_append.mp nd).2.2
  rcases splitLink h with A|A|⟨⟨s,B⟩,_⟩
  · exact A
  · exact absurd rfl (d a al a (linkMem A).1)
  obtain ⟨t,e⟩ := e
  rw [B] at e
  have := List.append_inj_right' e rfl
  simp at this;exact absurd this ne
theorem two_of (nd : l.Nodup) (s : ∃ t, l=a::t) (e : ∃ t, l=t++[b]) (ne : a≠b)
    (f : ∀ z∈l, z=a ∨ z=b) : l=[a,b] := by
  obtain ⟨t,rfl⟩ := s
  obtain ⟨q,r⟩ := List.nodup_cons.mp nd
  have g : ∀ z∈t, z=b := fun z m => (f z (List.mem_cons_of_mem _ m)).resolve_left (fun c => q (c ▸ m))
  cases t with
  | nil =>
    obtain ⟨u,e⟩ := e
    have := List.append_inj_right' (show ([]:List α)++[a]=u++[b] from e) rfl
    simp at this;exact absurd this ne
  | cons y t =>
    have y1 := g y (by simp)
    subst y1
    cases t with
    | nil => rfl
    | cons z t =>
      have z1 := g z (by simp)
      subst z1
      simp at r
end

/-! ## Order of the block words -/
/-- canonical stream and listed word of a run list at n=3(x+1) -/
abbrev st (x : Nat) (X : List Nat) : W := cz ((x+1)*(2+1)) X
abbrev en (x : Nat) (X : List Nat) : Word ((x+1)*(2+1)) := zw ((x+1)*(2+1)) X
def wAAB (x : Nat) : List Nat := [1,x-2,1,1,1,x-2,1,1,1,x]

theorem pos3 (x : Nat) : 0<(x+1)*(2+1) := Nat.mul_pos (by omega) (by omega)
section
variable (h : 6≤x)
include h
macro "shape" : tactic => `(tactic| (constructor <;> simp [Opus03.Order.Pos,wCAA,wCAB,wCBA,wCBB,wABA,wABB,wAAA,wBBB,wTop,wAAB] <;> omega))
theorem vCAA : Opus03.Valid ((x+1)*(2+1)) (wCAA x) := by shape
theorem vCAB : Opus03.Valid ((x+1)*(2+1)) (wCAB x) := by shape
theorem vCBA : Opus03.Valid ((x+1)*(2+1)) (wCBA x) := by shape
theorem vCBB : Opus03.Valid ((x+1)*(2+1)) (wCBB x) := by shape
theorem vABA : Opus03.Valid ((x+1)*(2+1)) (wABA x) := by shape
theorem vABB : Opus03.Valid ((x+1)*(2+1)) (wABB x) := by shape
theorem vAAA : Opus03.Valid ((x+1)*(2+1)) (wAAA x) := by shape
theorem vBBB : Opus03.Valid ((x+1)*(2+1)) (wBBB x) := by shape
theorem vTop : Opus03.Valid ((x+1)*(2+1)) (wTop x) := by shape
theorem vAAB : Opus03.Valid ((x+1)*(2+1)) (wAAB x) := by shape
theorem czAAB : Blk x (cz ((x+1)*(2+1)) (wAAB x)) (lA x false) (lA x false) (lA x true) := by
  refine ⟨cz_per _ _,(r0 (cz ((x+1)*(2+1)) (wAAB x))) ▸ czBlock (X:=wAAB x) (k:=0) (by omega) ?_,czBlock (by omega) ?_,czBlock (by omega) ?_⟩ <;>
  intro j l <;>
  simp only [wAAB,ones,lA,decide_eq_true_eq,
    reduceCtorEq,false_or,true_or,and_true,or_false] <;> omega
end

macro "ahead" : tactic => `(tactic| (
  apply (Opus05.cz_lt (pos3 _) (by assumption) (by assumption)).mp <;>
  simp only [Opus03.better,wCAA,wCAB,wCBA,wCBB,wABA,wABB,wAAA,wBBB,wTop,wAAB,List.length_cons,List.length_nil] <;>
  simp [Opus03.loop] <;> omega))

/-! ## The four block words inside the zone interval from A³ to ABA -/
theorem between_iff {D : Data x} (ρ : Ring x D) (bw : Big w) (pw : Per w ((x+1)*(2+1)))
    (lo : D.A ≼ w) (hi : w ≼ D.tailW 2 false) : w=st x (wABA x) ∨ w=st x (wAAA x) := by
  have h := ρ.six
  have m : mate D ≺ D.A := (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl).jump.lt
  have T := (terminal_iff D (by omega) bw pw).mp ⟨(m.le).tr lo,hi.tr (D.tCut (by omega)).lt.le⟩
  obtain ⟨a,f0⟩ := T 0 (by omega)
  obtain ⟨b,f1⟩ := T 1 (by omega)
  obtain ⟨c,f2⟩ := T 2 (by omega)
  rw [Nat.mul_zero,r0] at f0
  have B : Blk x w (lA x a) (lA x b) (lA x c) :=
    Blk.of (D:=D) pw (f0.tr (ρ.A a)) (f1.tr (ρ.A b)) (f2.tr (ρ.A c))
  cases a with
  | true =>
    exfalso
    apply lo
    refine leOfVal (n:=x+1) ?_ |>.strict ?_
    · rw [show value w (x+1)=value (mate D) (x+1) from f0.value_eq];exact mateLt D
    intro e
    have := congrArg (fun t => value t (x+1)) e
    simp only [show value w (x+1)=value (mate D) (x+1) from f0.value_eq] at this
    have := mateLt D
    omega
  | false =>
    cases b with
    | false =>
      cases c with
      | false => exact Or.inr (B.eq (czAAA h))
      | true =>
        exfalso
        have e := B.eq (czAAB h)
        subst e
        have r : R (st x (wAAB x)) (x+1)=st x (wABA x) := by
          refine Blk.eq (p:=lA x false) (q:=lA x true) (r:=lA x false) ?_ (czABA h)
          refine ⟨by unfold Per;rw [rr,Nat.add_comm,←rr];exact congrArg (fun t => R t _) (cz_per _ _),B.b1,?_,?_⟩
          · rw [rr];exact B.b2
          rw [rr,show x+1+(x+1+(x+1))=(x+1)*(2+1) by omega,
            show R (st x (wAAB x)) ((x+1)*(2+1))=_ from cz_per _ _]
          exact B.b0
        have := bw (x+1)
        rw [r] at this
        apply this
        have := vAAB h
        have := vABA h
        ahead
    | true =>
      cases c with
      | false => exact Or.inl (B.eq (czABA h))
      | true =>
        exfalso
        apply hi
        rw [B.eq (ρ.tail true)]
        exact (D.tCut (by omega)).lt

/-! ## Names of the endpoints -/
section
variable {D : Data x} (ρ : Ring x D)
include ρ
theorem isCAA : D.seg 3 2 false=st x (wCAA x) := (ρ.aux _).eq (czCAA ρ.six)
theorem isCAB : D.seg 3 2 true=st x (wCAB x) := (ρ.aux _).eq (czCAB ρ.six)
theorem isCBA : D.seg 3 1 false=st x (wCBA x) := (ρ.aux _).eq (czCBA ρ.six)
theorem isCBB : D.seg 3 1 true=st x (wCBB x) := (ρ.aux _).eq (czCBB ρ.six)
theorem isABA : D.tailW 2 false=st x (wABA x) := (ρ.tail _).eq (czABA ρ.six)
theorem isABB : D.tailW 2 true=st x (wABB x) := (ρ.tail _).eq (czABB ρ.six)
theorem isAAA : D.A=st x (wAAA x) := (ρ.cube false).eq (czAAA ρ.six)
theorem isBBB : flip D.A (x+1) x=st x (wBBB x) := (ρ.cube true).eq (czBBB ρ.six)

theorem next_CAB_CAA : OriginalNext ((x+1)*(2+1)) (st x (wCAB x)) (st x (wCAA x)) := by
  rw [←isCAB ρ,←isCAA ρ]
  exact D.lastCut (m:=2) (t:=2) (by omega) (by omega)

theorem next_CBA_CBB : OriginalNext ((x+1)*(2+1)) (st x (wCBA x)) (st x (wCBB x)) := by
  have par : ∀ b, P (D.seg 3 1 b) ((x+1)*(2+1))=!b := by
    intro b
    have f := D.firstParity (m:=3) (Data.run 3 1 b) (by omega)
    have t := D.seq (Data.run 3 1 b) (show 2<3 by omega)
    rw [show (x+1)*(2+1)=(x+1)*2+(x+1) from Nat.mul_succ _ _,pa]
    unfold Data.seg
    rw [t.par,f]
    simp only [Data.blk,if_neg (show (2:Nat)≠0 by decide),if_neg (show (2:Nat)≠1 by decide)]
    rw [altPar,D.ao]
    cases b <;> decide
  have pr : EqP (D.seg 3 1 false) (D.seg 3 1 true) (3*x+2) := by
    rw [isCBA ρ,isCBB ρ]
    have h := ρ.six
    intro i l
    refine ((czCBA h).at (i:=i) (by omega)).trans (Eq.trans ?_ ((czCBB h).at (i:=i) (by omega)).symm)
    split
    · rfl
    split
    · rfl
    exact decide_eq_decide.mpr (by simp;omega)
  rw [←isCBA ρ,←isCBB ρ]
  have pa := par false
  have pb := par true
  have p0 := D.segPer 3 1 false
  have p1 := D.segPer 3 1 true
  change Per _ ((x+1)*(2+1)) at p0 p1
  rw [show (x+1)*(2+1)=3*x+2+1 by omega] at pa pb p0 p1 ⊢
  exact rawNext p0 p1 (D.segBig (by omega) _ _) (D.segBig (by omega) _ _) pr pa pb

/-! ## All eight words, and the deleted neighbour, avoid the zones of every other root -/
abbrev Clr (D : Data x) (w : W) : Prop := Clear (Job.mk (n:=(x+1)*(2+1)) x 2 D (by omega) (by omega) rfl) w
theorem cCAA : Clr D (st x (wCAA x)) :=
  clearBlk ρ ((isCAA ρ) ▸ D.segBig (by omega) _ _) (Or.inl rfl) rfl (czCAA ρ.six)
theorem cCAB : Clr D (st x (wCAB x)) :=
  clearBlk ρ ((isCAB ρ) ▸ D.segBig (by omega) _ _) (Or.inl rfl) rfl (czCAB ρ.six)
theorem cCBA : Clr D (st x (wCBA x)) :=
  clearBlk ρ ((isCBA ρ) ▸ D.segBig (by omega) _ _) (Or.inl rfl) rfl (czCBA ρ.six)
theorem cCBB : Clr D (st x (wCBB x)) :=
  clearBlk ρ ((isCBB ρ) ▸ D.segBig (by omega) _ _) (Or.inl rfl) rfl (czCBB ρ.six)
theorem cABA : Clr D (st x (wABA x)) :=
  clearBlk ρ ((isABA ρ) ▸ D.tBig (by omega) _) (Or.inr ⟨_,rfl⟩) rfl (czABA ρ.six)
theorem cABB : Clr D (st x (wABB x)) :=
  clearBlk ρ ((isABB ρ) ▸ D.tBig (by omega) _) (Or.inr ⟨_,rfl⟩) rfl (czABB ρ.six)
theorem cAAA : Clr D (st x (wAAA x)) :=
  clearBlk ρ ((isAAA ρ) ▸ D.big) (Or.inr ⟨_,rfl⟩) rfl (czAAA ρ.six)
theorem cBBB : Clr D (st x (wBBB x)) :=
  clearBlk ρ (nextTop ρ).bx (Or.inr ⟨_,rfl⟩) rfl (czBBB ρ.six)
end

/-! ## The joint statement -/
/-- One construction: `Q` the unrepaired list, `P` the finished repaired path. `Q` is
`pre · s1 · ABA, AAA · post`; relative to `pre · AAA, ABA · s1 · post`, `P` keeps the order and every adjacency
of all words that avoid the zones of the other roots. -/
structure Joint (x : Nat) (D : Data x) (Q P pre s1 post : List (Word ((x+1)*(2+1)))) : Prop where
  ring : Ring x D
  prot : Dispatch.Protected (pos3 x) (DD.Blocks.keep []) Q P
  split : Q=pre++s1++[en x (wABA x),en x (wAAA x)]++post
  preEnd : ∃ l, pre=l++[en x (wCAA x)]
  s1Start : ∃ l, s1=en x (wCBA x)::l
  s1End : ∃ l, s1=l++[en x (wABB x)]
  postStart : ∃ l, post=en x (wBBB x)::l
  clear : Preserves (mark _ (Clr D)) (pre++[en x (wAAA x),en x (wABA x)]++s1++post) P

theorem keepSafe {n : Nat} : DD.Blocks.keep (n:=n) []=mark n (Safe n) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [retained,marked]
  constructor <;> rintro ⟨w,a,b⟩
  · rcases a with ⟨_,k,_⟩|a
    · cases k
    exact ⟨w,a,b⟩
  exact ⟨w,Or.inr a,b⟩

theorem orderedNodup {n : Nat} {hn : 0<n} {l : List (Word n)} (O : Ordered hn l) : l.Nodup :=
  O.2.imp fun {a b} t e => by subst e;exact Nat.lt_irrefl _ t

theorem jointTrace (h : 6≤x) (ev : x%2=0) : ∃ D Q P pre s1 post, Joint x D Q P pre s1 post := by
  obtain ⟨D,ρ⟩ := ring_exists h ev
  have cu := cCAA ρ
  have cv := cCBA ρ
  rw [←isCAA ρ] at cu
  rw [←isCBA ρ] at cv
  obtain ⟨pre,s1,s2,post,t,a,b,T,Sp,Z,pm,I1,I2⟩ := traceThree (n:=(x+1)*(2+1)) D (pos3 x) (by omega) cu cv
  obtain ⟨ord,e1,e2,e3,e4,e5,e6,mem⟩ := T
  have two : s2=[en x (wABA x),en x (wAAA x)] := by
    rw [isABA ρ,tag_cz (pos3 x) (vABA h)] at e4
    rw [isAAA ρ,tag_cz (pos3 x) (vAAA h)] at e5
    apply two_of _ e4 e5
    · intro e
      have := zw_inj (pos3 x) (vABA h) (vAAA h) e
      simp [wABA,wAAA] at this
    · intro z zm
      have zq : z∈pre++s1++s2++post := by simp [zm]
      have sm := (ord.1 z).mp zq
      by_cases za : z=en x (wABA x)
      · exact Or.inl za
      right
      have nz : Nonzero (stream (pos3 x) z) := by
        apply Classical.byContradiction;intro q
        have zero : ∀ i, stream (pos3 x) z i=false := fun i => Bool.eq_false_iff.mpr fun g => q ⟨i,g⟩
        have pz : ∀ i, P (stream (pos3 x) z) i=false := by
          intro i;induction i with
          | zero => rfl
          | succ i ih => rw [P,ih,zero];rfl
        have vz : ∀ i, value (stream (pos3 x) z) i=0 := by
          intro i;induction i with
          | zero => rfl
          | succ i ih => simp [value,ih,pz]
        obtain ⟨l,e⟩ := e4
        have o2 := (List.pairwise_append.mp (List.pairwise_append.mp ord.2).1).2.1
        rw [e] at o2 zm
        have := (List.pairwise_cons.mp o2).1 z ((List.mem_cons.mp zm).resolve_left za)
        rw [vz] at this;omega
      have ps := DD.periodic (pos3 x) z
      have bg := sm.top (k:=(x+1)*(2+1)-1) (by rwa [Nat.sub_add_cancel (pos3 x)]) nz
      have pw := ps.rot ((x+1)*(2+1)-1)
      have back := retag (pos3 x) z
      have hd := (mem _ bg pw ⟨0,by
        have := sm.last (k:=(x+1)*(2+1)-1) (by rwa [Nat.sub_add_cancel (pos3 x)]) nz
        simpa [R] using this⟩).mp (by rw [back];exact zm)
      rcases between_iff ρ bg pw hd.1 hd.2 with e|e
      · exact absurd (by rw [←back,e,tag_cz (pos3 x) (vABA h)]) za
      rw [←back,e,tag_cz (pos3 x) (vAAA h)]
    have := orderedNodup ord
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  subst two
  have e7 : ∃ l, post=en x (wBBB x)::l := by
    obtain ⟨l,e⟩ := e6
    refine ⟨l,e.trans ?_⟩
    rw [isBBB ρ,tag_cz (pos3 x) (vBBB h)]
  rw [isCAA ρ,tag_cz (pos3 x) (vCAA h)] at e1
  rw [isCBA ρ,tag_cz (pos3 x) (vCBA h)] at e2
  rw [isABB ρ,tag_cz (pos3 x) (vABB h)] at e3
  have sp : Spans (pos3 x) 0 (pre++s1++[en x (wABA x),en x (wAAA x)]++post) :=
    ⟨(pm.map _).nodup_iff.mp Sp.1,fun z m => Sp.2.1 z (pm.mem_iff.mpr m),
      fun z v => (pm.map _).mem_iff.mp (Sp.2.2 z v)⟩
  exact ⟨D,pre++s1++[en x (wABA x),en x (wAAA x)]++post,t,pre,s1,post,ρ,⟨ord,sp,pm,⟨a,b,Z⟩,by rw [keepSafe (n:=(x+1)*(2+1))];exact I2⟩,rfl,e1,e2,e3,e7,by simpa using I1⟩
end Opus05
#print axioms Opus05.jointTrace

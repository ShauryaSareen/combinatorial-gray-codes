import Deficit5
import Disp4
/-! All fields of `Facts` for the one repaired path, hence `Dispatch.Valid`, for every odd `n ≥ 17`. -/
open DD Flux
open DD.Blocks (tag Safe At)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n mm : Nat} {hn : 0<n} {Q P : List (Word n)} {k k' : Nat×Nat} {p p' x x' y : Z}

theorem cu_len (a : Cu n k p x y) : y.length≠12 := by
  intro e
  cases a <;> rename_i ek ep ex ey <;> subst ey <;> simp at e

/-! ### The two ends of `P` -/
theorem ends_ok (pr : Prot hn Q P) (n17 : 17≤n) :
    (∀ v l, P=v::l → ¬band 3 v) ∧ (∀ v l, P=l++[v] → ¬band 3 v) := by
  have S := Opus02.spansP pr
  have st := Opus02.pathStep pr
  have mem : ∀ b, ∃ j d, At P j d ∧ rep hn d=rep hn (Opus02.dent n b) := by
    intro b
    obtain ⟨d,m,e⟩ := List.mem_map.mp (S.2.2 (Opus02.dent n b) ⟨Nat.zero_le _,by
      unfold weight; simpa using List.length_filter_le (Opus02.dent n b) (List.finRange n)⟩)
    obtain ⟨j,J⟩ := List.mem_iff_getElem.mp m
    exact ⟨j,d,J,e⟩
  obtain ⟨j0,d0,J0,e0⟩ := mem false
  obtain ⟨j1,d1,J1,e1⟩ := mem true
  have nb : ∀ b, ¬band 3 (Opus02.flat n b) := by
    intro b; rw [band,Opus02.weightFlat]; cases b <;> simp <;> omega
  have fne : Opus02.flat n false≠Opus02.flat n true := by
    intro e; have := congrFun e ⟨0,hn⟩; simp [Opus02.flat] at this
  have long : 2≤P.length := by
    have : d0≠d1 := by
      rintro rfl
      have := BandFlow.wt_eq (e0.symm.trans e1)
      rw [Opus02.weightDent hn,Opus02.weightDent hn] at this; simp at this; omega
    have a := J0.lt; have b := J1.lt
    by_cases q : j0=j1
    · subst q; exact absurd (J0.uniq J1) this
    · omega
  have key : ∃ b b', At P 0 (Opus02.flat n b) ∧ At P (P.length-1) (Opus02.flat n b') := by
    rcases Opus02.constEnd S st long J0 e0 with ⟨a,_⟩|⟨a,_⟩ <;>
      rcases Opus02.constEnd S st long J1 e1 with ⟨c,_⟩|⟨c,_⟩
    · exact absurd (a.uniq c) fne
    · exact ⟨_,_,a,c⟩
    · exact ⟨_,_,c,a⟩
    · exact absurd (a.uniq c) fne
  obtain ⟨b,b',B,B'⟩ := key
  constructor
  · intro v l e
    have : At P 0 v := by subst e; exact ⟨by simp,rfl⟩
    rw [this.uniq B]; exact nb b
  · intro v l e
    have : At P (P.length-1) v := by subst e; exact ⟨by simp,by simp⟩
    rw [this.uniq B']; exact nb b'

/-! ### Chains by name -/
def cid (n : Nat) (k : Nat×Nat) : Chain :=
  if k.1=0 then (if k.2=0 then s0 n else s1 n) else if k.1=2 then t2 n k.2 else t1 n k.2
def ids (mm : Nat) : List (Nat×Nat) :=
  (0,0)::(0,1)::((List.range (mm-2)).map (fun i => (2,i+1)) ++ (List.range (mm-1)).map (fun i => (1,i+1)))
theorem chains_ids (o : n=2*mm+1) : chains n=(ids mm).map (cid n) := by
  have hm : m n = mm := by unfold m; omega
  unfold chains ids; rw [hm]
  simp only [List.map_cons,List.map_append,List.map_map]
  rfl
theorem mem_ids {k : Nat×Nat} : k∈ids mm ↔ k=(0,0) ∨ k=(0,1) ∨ (∃ c, 1≤c ∧ c+2≤mm ∧ k=(2,c)) ∨ ∃ c, 1≤c ∧ c+1≤mm ∧ k=(1,c) := by
  simp only [ids,List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (h|h|⟨i,l,h⟩|⟨i,l,h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨i+1,by omega,by omega,h.symm⟩))
    · exact .inr (.inr (.inr ⟨i+1,by omega,by omega,h.symm⟩))
  · rintro (h|h|⟨c,l,l',h⟩|⟨c,l,l',h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨c-1,by omega,by rw [h]; congr 1; omega⟩))
    · exact .inr (.inr (.inr ⟨c-1,by omega,by rw [h]; congr 1; omega⟩))
theorem ids_nodup : (ids mm).Nodup := by
  unfold ids
  rw [List.nodup_cons,List.nodup_cons,List.nodup_append]
  refine ⟨by simp,by simp,nodup_map_of _ List.nodup_range (by simp),nodup_map_of _ List.nodup_range (by simp),?_⟩
  intro a ma b mb e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ma
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mb
  simp at e
theorem good_id (n17 : 17≤n) (o : n=2*mm+1) {k : Nat×Nat} (h : k∈ids mm) : W.Good hn k (cid n k) := by
  rcases mem_ids.mp h with rfl|rfl|⟨c,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · exact W.good_s0 n17 o
  · exact W.good_s1 n17 o
  · exact W.good_t2 n17 o a (by omega)
  · exact W.good_t1 n17 o a (by omega)

theorem W.Run.step : ∀ {s u : Z} {l : List (Z×Z)}, W.Run hn k s l u → ∀ e∈l, ∃ p, W.Step hn k p e
  | _, _, [], _, e, h => by simp at h
  | s, _, a::l, r, e, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨s,r.1⟩
    · exact W.Run.step r.2 e h
theorem W.Step.facts (h : W.Step hn k p (x,y)) (n17 : 17≤n) : Valid n x ∧ Valid n y ∧ odds x=odds p+1 ∧
    (odds y=odds x+1 ∨ (odds y+1=odds x ∧ p.length=8 ∧ y.length=12)) := by
  rcases h with h|⟨h,_,e,ep⟩
  · exact ⟨h.st.lo.1,h.st.hi.1,h.st.step,.inl h.st.up⟩
  · have q := e.eq; have a := e.big; have b := e.len; have c := e.step
    simp only [Prod.mk.injEq] at q
    obtain ⟨rfl,rfl⟩ := q
    refine ⟨?_,?_,c,?_⟩
    · unfold wABA; vv4
    · unfold wCBA; vv4
    · right; subst ep; refine ⟨?_,rfl,rfl⟩; simp [wABA,wCBA,odds]; omega
theorem W.Run.up (n17 : 17≤n) : ∀ {s u : Z} {l : List (Z×Z)}, W.Run hn k s l u →
    (∀ e∈l, odds s<odds e.2 ∨ (odds s=odds e.2 ∧ s.length=8 ∧ e.2.length=12)) ∧ l.Pairwise (fun e f => e.2≠f.2)
  | _, _, [], _ => ⟨by simp,List.Pairwise.nil⟩
  | s, _, a::l, r => by
    obtain ⟨h1,h2⟩ := W.Run.up n17 r.2
    have f := W.Step.facts (x:=a.1) (y:=a.2) r.1 n17
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,h2⟩⟩
    · intro e m
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have := h1 e m; omega
    · intro e m q
      have := h1 e m; rw [q] at this; omega

/-- the odd end of a cut determines the chain -/
theorem step_id (n17 : 17≤n) (o : n=2*mm+1) (a : W.Step hn k p (x,y)) (b : W.Step hn k' p' (x',y)) : k=k' := by
  rcases a with a|⟨h,e,a,_⟩ <;> rcases b with b|⟨h',e',b,_⟩
  · exact cu_id n17 o b.cu a.cu
  · have q := (Prod.mk.inj b.eq).2
    exact absurd (by rw [q]; rfl) (cu_len a.cu)
  · have q := (Prod.mk.inj a.eq).2
    exact absurd (by rw [q]; rfl) (cu_len b.cu)
  · have := a.len; have := b.len
    rw [e,e',show h=h' by omega]

/-- every cut has a chain and a step -/
theorem cut_step (n17 : 17≤n) (o : n=2*mm+1) {e : Z×Z} (h : e∈allCuts n) : ∃ k∈ids mm, ∃ p, W.Step hn k p e := by
  obtain ⟨c,mc,me⟩ := List.mem_flatMap.mp h
  rw [chains_ids o] at mc
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mc
  obtain ⟨u,r,_⟩ := good_id (hn:=hn) n17 o mk
  obtain ⟨p,s⟩ := W.Run.step r e me
  exact ⟨k,mk,p,s⟩

/-! ### Distinctness -/
theorem cuts_apart (hn : 0<n) (n17 : 17≤n) (o : n=2*mm+1) :
    (allCuts n).Pairwise (fun e f => zw n e.2≠zw n f.2) := by
  unfold allCuts
  rw [chains_ids o,List.pairwise_flatMap]
  constructor
  · intro c mc
    obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mc
    obtain ⟨u,r,_⟩ := good_id (hn:=hn) n17 o mk
    refine List.Pairwise.imp_of_mem ?_ (W.Run.up n17 r).2
    intro e f me mf ne q
    obtain ⟨_,s⟩ := W.Run.step r e me
    obtain ⟨_,t⟩ := W.Run.step r f mf
    have a := (W.Step.facts (x:=e.1) (y:=e.2) s n17).2.1
    have b := (W.Step.facts (x:=f.1) (y:=f.2) t n17).2.1
    exact ne (zw_inj hn a b q)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ids_nodup
    intro k k' mk mk' ne e me f mf q
    obtain ⟨u,r,_⟩ := good_id (hn:=hn) n17 o mk
    obtain ⟨u',r',_⟩ := good_id (hn:=hn) n17 o mk'
    obtain ⟨p,s⟩ := W.Run.step r e me
    obtain ⟨p',t⟩ := W.Run.step r' f mf
    have a := (W.Step.facts (x:=e.1) (y:=e.2) s n17).2.1
    have b := (W.Step.facts (x:=f.1) (y:=f.2) t n17).2.1
    obtain ⟨e1,e2⟩ := e; obtain ⟨f1,f2⟩ := f
    have q := zw_inj hn a b q
    simp only at q; subst q
    exact ne (step_id n17 o s t)

theorem mem_straight {e : Z×Z} (h : e∈(switches n).flatMap Sw.straight) :
    ∃ s∈switches n, e=(s.a,s.b) ∨ e=(s.c,s.d) := by
  obtain ⟨s,ms,h⟩ := List.mem_flatMap.mp h
  exact ⟨s,ms,by simpa [Sw.straight] using h⟩

theorem val_sw (n17 : 17≤n) (o : n=2*mm+1) {s : Sw Z} (h : s∈switches n) :
    (Valid n s.a ∧ Valid n s.b) ∧ (Valid n s.c ∧ Valid n s.d) := by
  rcases mem_switches n17 o h with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · unfold sig; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> vv4
  · unfold msw mLo mHi; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> vv4
  · unfold rsw wCAA wCAB wCBB wCBA; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> vv4
  · unfold lam; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> (try split) <;> vv4

/-- no straight switch edge is a cut -/
theorem straight_not_cut (hn : 0<n) (n17 : 17≤n) (o : n=2*mm+1) {s : Sw Z} (h : s∈switches n) {e : Z×Z}
    (m : e=(s.a,s.b) ∨ e=(s.c,s.d)) : ¬W.Step hn k p e := by
  intro st
  rcases st with st|⟨h',_,st,_⟩
  · have cu := st.cu
    have low := cu_low n17 o cu
    have len := cu_len cu
    have mhi := cu_mhi n17 o cu
    rcases mem_switches n17 o h with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
    · rcases m with rfl|rfl
      · simp [sig,clr,mLo] at low
      · simp [sig,clr,mLo] at low
    · rcases m with rfl|rfl
      · simp [msw,clr,mLo,mHi] at low
      · have := mhi rfl
        simp [msw,mLo] at this
    · rcases m with rfl|rfl
      · exact len rfl
      · exact len rfl
    · by_cases c2 : c=2
      · rcases m with rfl|rfl
        · simp [lam,clr,mLo,c2] at low
        · simp [lam,clr,mLo,c2] at low; try (split at low <;> simp at low)
      · rcases m with rfl|rfl
        · simp [lam,clr,mLo,c2] at low
        · simp [lam,clr,mLo,c2] at low
  · have q := st.eq
    rcases mem_switches n17 o h with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
    · rcases m with rfl|rfl <;> simp [sig,wABA] at q
    · rcases m with rfl|rfl <;> simp [msw,mLo,wABA] at q
    · rcases m with rfl|rfl <;> simp [rsw,wCAA,wCBB,wABA] at q <;> omega
    · by_cases c2 : c=2 <;> rcases m with rfl|rfl <;> simp [lam,c2,wABA] at q

theorem straight_apart (hn : 0<n) (n17 : 17≤n) (o : n=2*mm+1) :
    ((switches n).flatMap Sw.straight).Pairwise (fun e f => zw n e.1≠zw n f.1) := by
  have hm : m n = mm := by unfold m; omega
  have key : ((switches n).flatMap Sw.straight).Pairwise (fun e f => e.1≠f.1) := by
    rw [List.pairwise_flatMap]
    constructor
    · intro s ms
      simp only [Sw.straight,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq,false_imp_iff,implies_true,List.Pairwise.nil,and_true]
      rcases mem_switches n17 o ms with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
      · simp [sig]
      · simp [msw,mLo]
      · simp [rsw,wCAA,wCBB]
      · by_cases c2 : c=2 <;> simp [lam,c2]
    · have st : ∀ (s : Sw Z) (e : Z×Z), e∈s.straight → e.1=s.a ∨ e.1=s.c := by
        intro s e h; simp only [Sw.straight,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl; exact .inl rfl; exact .inr rfl
      have red : (switches n).Pairwise (fun s t => s.a≠t.a ∧ s.a≠t.c ∧ s.c≠t.a ∧ s.c≠t.c) := by
        unfold switches; rw [hm]
        have lm : ∀ t, t∈(List.range (mm-2)).map (fun i => lam n (i+2)) → ∃ c, 2≤c ∧ c+1≤mm ∧ t=lam n c := by
          intro t h; obtain ⟨i,l,rfl⟩ := List.mem_map.mp h; have := List.mem_range.mp l
          exact ⟨i+2,by omega,by omega,rfl⟩
        have rm : ∀ t, t∈(if n%3=0 then [rsw (n/3-1)] else []) → t=rsw (n/3-1) := by
          intro t h; split at h <;> simp at h; exact h
        rw [List.pairwise_cons,List.pairwise_cons,List.pairwise_append]
        refine ⟨?_,?_,?_,?_,?_⟩
        · intro t h
          rcases List.mem_cons.mp h with rfl|h
          · simp [sig,msw,mLo]
          rcases List.mem_append.mp h with h|h
          · rw [rm t h]; simp [sig,rsw,wCAA,wCBB]
          · obtain ⟨c,a,b,rfl⟩ := lm t h
            by_cases c2 : c=2 <;> simp [sig,lam,c2]
        · intro t h
          rcases List.mem_append.mp h with h|h
          · rw [rm t h]; simp [msw,mLo,rsw,wCAA,wCBB]
          · obtain ⟨c,a,b,rfl⟩ := lm t h
            by_cases c2 : c=2 <;> simp [msw,mLo,lam,c2]
        · split <;> simp
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ List.nodup_range
          intro i j mi mj ne
          have := List.mem_range.mp mi; have := List.mem_range.mp mj
          by_cases i0 : i=0 <;> by_cases j0 : j=0 <;> simp [lam,i0,j0] <;> omega
        · intro s hs t ht
          rw [rm s hs]
          obtain ⟨c,a,b,rfl⟩ := lm t ht
          by_cases c2 : c=2 <;> simp [rsw,wCAA,wCBB,lam,c2]
      refine red.imp ?_
      intro s t ⟨h1,h2,h3,h4⟩ e me f mf q
      rcases st s e me with a|a <;> rcases st t f mf with b|b <;> rw [a,b] at q <;> contradiction
  refine List.Pairwise.imp_of_mem ?_ key
  intro e f me mf ne q
  obtain ⟨s,ms,hs⟩ := mem_straight me
  obtain ⟨t,mt,ht⟩ := mem_straight mf
  have vs := val_sw n17 o ms; have vt := val_sw n17 o mt
  have ve : Valid n e.1 := by rcases hs with rfl|rfl; exact vs.1.1; exact vs.2.1
  have vf : Valid n f.1 := by rcases ht with rfl|rfl; exact vt.1.1; exact vt.2.1
  exact ne (zw_inj hn ve vf q)

theorem distinct_ok (hn : 0<n) (n17 : 17≤n) (o : n=2*mm+1) : (cutArcs n ++ straightArcs n).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · unfold cutArcs up
    rw [List.Nodup,List.pairwise_map]
    exact (cuts_apart hn n17 o).imp (fun h e => h (Prod.mk.inj e).2)
  · unfold straightArcs up
    rw [List.Nodup,List.pairwise_map]
    exact (straight_apart hn n17 o).imp (fun h e => h (Prod.mk.inj e).1)
  · intro a ma b mb q
    subst q
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp ma
    obtain ⟨f,mf,q⟩ := List.mem_map.mp mb
    obtain ⟨k,_,p,st⟩ := cut_step (hn:=hn) n17 o me
    obtain ⟨s,ms,hs⟩ := mem_straight mf
    have v := W.Step.facts (x:=e.1) (y:=e.2) st n17
    have vs := val_sw n17 o ms
    obtain ⟨q1,q2⟩ := Prod.mk.inj q
    have : f=e := by
      rcases hs with rfl|rfl
      · exact Prod.ext (zw_inj hn vs.1.1 v.1 q1) (zw_inj hn vs.1.2 v.2.1 q2)
      · exact Prod.ext (zw_inj hn vs.2.1 v.1 q1) (zw_inj hn vs.2.2 v.2.1 q2)
    subst this
    exact straight_not_cut hn n17 o ms hs st

/-- **All balance facts, for one path.** -/
theorem facts_ok (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P) : Facts hn P where
  span := Opus02.spansP pr
  walk := by obtain ⟨_,_,r⟩ := pr.path; exact r.walk
  first := (ends_ok pr n17).1
  last := (ends_ok pr n17).2
  deficit := deficit_ok pr n17 o exc
  cutIn := cut_ok pr (fun x h => (exc x h).toExcTrace) n17 o
  straightIn := straight_ok pr (fun x h => (exc x h).toExcTrace) n17 o
  distinct := distinct_ok hn n17 o
  addOk := add_ok pr (fun x h => (exc x h).toExcTrace) n17 o
  altOk := fun s h => ⟨(sw_ok pr (fun x h => (exc x h).toExcTrace) n17 o s h).ad,(sw_ok pr (fun x h => (exc x h).toExcTrace) n17 o s h).cb⟩

/-- **Degree balance.** The board is valid on the constructed path for every odd `n ≥ 17`, `3 ∣ n` included. -/
theorem valid (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P) :
    Dispatch.Valid (board n P hn) := valid_of_facts (facts_ok pr n17 o exc) (by omega)
end Board4
#print axioms Board4.valid

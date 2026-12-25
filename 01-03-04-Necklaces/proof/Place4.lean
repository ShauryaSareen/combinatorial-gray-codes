import Chains4
import PivotClose
/-! Cuts, additions and switch edges placed in the one repaired list `P`. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z} {Q P : List (Word n)}
abbrev Prot (hn : 0<n) (Q P : List (Word n)) := Dispatch.Protected hn (DD.Blocks.keep (n:=n) []) Q P
/-- the exceptional input, on the same list -/
abbrev Exc (n : Nat) (P : List (Word n)) := ∀ x, n=3*(x+1) → ExcTrace n x P

theorem Saf.mem (pr : Prot hn Q P) (h : Saf hn X) : zw n X ∈ P := by
  rw [zw_tag hn h.1]
  have k : DD.Blocks.keep (n:=n) [] (tag n (strm hn (tagL X)))=true := DD.Blocks.retained.mpr ⟨_,.inr h.2,rfl⟩
  exact pr.perm.mem_iff.mpr ((Opus02.keptSafe h.2 k).memQ pr.order)

/-- even band entry -/
def Ev (P : List (Word n)) (X : Z) : Prop := zw n X ∈ P ∧ band 3 (zw n X) ∧ weight (zw n X)%2=0
def Od (P : List (Word n)) (X : Z) : Prop := zw n X ∈ P ∧ band 3 (zw n X) ∧ weight (zw n X)%2=1

theorem ev_of (m : zw n X ∈ P) (s : X.sum=n) (a : odds X%2=0) (b : 3≤odds X) (c : odds X+3≤n) : Ev P X := by
  refine ⟨m,?_,?_⟩ <;> simp only [band,weight_zw s] <;> omega
theorem od_of (m : zw n X ∈ P) (s : X.sum=n) (a : odds X%2=1) (b : 3≤odds X) (c : odds X+3≤n) : Od P X := by
  refine ⟨m,?_,?_⟩ <;> simp only [band,weight_zw s] <;> omega

theorem St.near (pr : Prot hn Q P) {p : Z} {e : Z×Z} (s : St hn p e) : Near P (zw n e.1) (zw n e.2) :=
  near_gray pr s.lo s.hi s.gray
theorem Step.ok (pr : Prot hn Q P) (exc : Exc n P) {p : Z} {e : Z×Z} (s : Step hn p e) :
    Near P (zw n e.1) (zw n e.2) ∧ Ev P e.1 ∧ Od P e.2 := by
  rcases s with s|⟨h,s⟩
  · have := s.near pr
    have h1 := s.even; have h2 := s.up; have h3 := s.floor; have h4 := s.roof
    exact ⟨this,ev_of this.left s.lo.1.sum (by omega) (by omega) (by omega),
      od_of this.right s.hi.1.sum (by omega) (by omega) (by omega)⟩
  · have b := s.big; have l := s.len
    have t := (exc (2*h) (by omega)).aba_cba
    rw [s.eq]
    refine ⟨t,ev_of t.left ?_ ?_ ?_ ?_,od_of t.right ?_ ?_ ?_ ?_⟩ <;>
      simp only [wABA,wCBA,odds,List.sum_cons,List.sum_nil] <;> omega

section
variable {mm : Nat}
theorem src_ok (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) : ∀ c ∈ chains n, Od P c.src := by
  have hm : m n = mm := by unfold m; omega
  have hs : Od P (sigma n) := by
    refine od_of ((w_sigma n mm hn n17 o).mem pr) ?_ ?_ ?_ ?_ <;> simp only [sigma,odds,List.sum_cons,List.sum_nil] <;> omega
  intro c hc
  unfold chains at hc
  rw [hm] at hc
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hc
  rcases hc with rfl|rfl|⟨i,l,rfl⟩|⟨i,l,rfl⟩
  · exact hs
  · exact hs
  · have h : Od P [n-(i+1)-3,1,i+1,2] := by
      refine od_of ((w_xm n mm (i+1) hn n17 o (by omega) (by omega)).mem pr) ?_ ?_ ?_ ?_ <;>
        simp only [odds,List.sum_cons,List.sum_nil] <;> omega
    rwa [show [n-(i+1)-3,1,i+1,2] = (t2 n (i+1)).src by show _ = xm n (i+1); zeq] at h
  · have h : Od P [n-(i+1)-3,2,i+1,1] := by
      refine od_of ((w_xp n mm (i+1) hn n17 o (by omega) (by omega)).mem pr) ?_ ?_ ?_ ?_ <;>
        simp only [odds,List.sum_cons,List.sum_nil] <;> omega
    rwa [show [n-(i+1)-3,2,i+1,1] = (t1 n (i+1)).src by show _ = xp n (i+1); zeq] at h

theorem ev_za (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) {x : Nat} (l : x+1≤mm) : Ev P (za n x) := by
  by_cases x0 : x=0
  · subst x0
    show Ev P [2,n-4,1,1]
    refine ev_of ((w_za0 n mm hn n17 o).mem pr) ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
  by_cases e : x%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, x=2*h := ⟨x/2,by omega⟩
    rw [za_even (by omega)]
    have := (w_tl n mm h hn n17 o (by omega) (by omega)).mem pr
    rw [show n-2*h-4=n-4-2*h by omega] at this
    refine ev_of this ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
  · obtain ⟨h,rfl⟩ : ∃ h, x=2*h+1 := ⟨x/2,by omega⟩
    rw [za_odd]
    have := (w_thi n mm (mm-1-h) hn n17 o (by omega) (by omega) (by omega)).mem pr
    rw [show [1,2*(mm-1-h)-2,1,1,1,n-2*(mm-1-h)-2] = [1,n-5-2*h,1,1,1,2*h+1] by zeq] at this
    refine ev_of this ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
theorem ev_zg (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) {x : Nat} (l : x+1≤mm) (x1 : x≠1) :
    Ev P (zg n x) := by
  by_cases x0 : x=0
  · subst x0
    show Ev P [2,n-5,1,2]
    refine ev_of ((w_zg0 n mm hn n17 o).mem pr) ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
  by_cases e : x%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, x=2*h := ⟨x/2,by omega⟩
    by_cases a : 6*h+5≤n
    · rw [zg_low (by omega) a]
      have := (w_tlow n mm h hn n17 o (by omega) (by omega)).mem pr
      rw [show n-4*h-5=n-5-4*h by omega] at this
      refine ev_of this ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
    by_cases b : n=6*h+3
    · rw [zg_mid (by omega) b]
      refine ev_of (exc (2*h) (by omega)).bbb_top.left ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
    · rw [zg_hi (by omega) (by omega)]
      have := (w_thi n mm h hn n17 o (by omega) (by omega) (by omega)).mem pr
      rw [show n-2*h-2=n-2-2*h by omega] at this
      refine ev_of this ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega
  · obtain ⟨h,rfl⟩ : ∃ h, x=2*h+1 := ⟨x/2,by omega⟩
    rw [zg_odd]
    have := (w_tl n mm (mm-1-h) hn n17 o (by omega) (by omega)).mem pr
    rw [show [1,2*(mm-1-h),1,n-2*(mm-1-h)-4,1,1] = [1,n-3-2*h,1,2*h-1,1,1] by zeq] at this
    refine ev_of this ?_ ?_ ?_ ?_ <;> simp only [odds,List.sum_cons,List.sum_nil] <;> omega

theorem snk_ok (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) : ∀ c ∈ chains n, Ev P c.sink := by
  have hm : m n = mm := by unfold m; omega
  intro c hc
  unfold chains at hc
  rw [hm] at hc
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hc
  rcases hc with rfl|rfl|⟨i,l,rfl⟩|⟨i,l,rfl⟩
  · exact ev_za (x:=0) pr n17 o (by omega)
  · exact ev_zg (x:=2) pr exc n17 o (by omega) (by omega)
  · simp only [t2]; split
    · exact ev_za (x:=1) pr n17 o (by omega)
    · exact ev_za (x:=i+1+1) pr n17 o (by omega)
  · simp only [t1]
    by_cases e1 : i+1=1
    · rw [if_pos e1]; exact ev_zg (x:=5) pr exc n17 o (by omega) (by omega)
    by_cases e2 : i+1=2
    · rw [if_neg e1,if_pos e2]; exact ev_zg (x:=0) pr exc n17 o (by omega) (by omega)
    by_cases e3 : i+1=3
    · rw [if_neg e1,if_neg e2,if_pos e3]; exact ev_za (x:=2) pr n17 o (by omega)
    by_cases e5 : i+1=5
    · rw [if_neg e1,if_neg e2,if_neg e3,if_pos e5]; exact ev_zg (x:=3) pr exc n17 o (by omega) (by omega)
    · rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5]; exact ev_zg (x:=i+1) pr exc n17 o (by omega) e1

theorem cut_ok (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) :
    ∀ e ∈ cutArcs n, Near P e.1 e.2 ∧ Proper P e := by
  intro e he
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp he
  obtain ⟨c,mc,mz⟩ := List.mem_flatMap.mp mz
  obtain ⟨u,r,_⟩ := good_all (hn:=hn) n17 o c mc
  obtain ⟨p,s⟩ := r.step z mz
  exact s.ok pr exc
theorem add_ok (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) :
    ∀ e ∈ addArcs n, OrbAdj hn e.1 e.2 ∧ Proper P e := by
  intro e he
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp he
  obtain ⟨c,mc,mz⟩ := List.mem_flatMap.mp mz
  obtain ⟨u,r,a,_⟩ := good_all (hn:=hn) n17 o c mc
  obtain ⟨x,y,w⟩ := r.adds a z mz
  refine ⟨x,?_,?_⟩
  · rcases y with y|⟨d,md,y⟩
    · rw [y]; exact snk_ok pr exc n17 o c mc
    · obtain ⟨p,s⟩ := r.step d md; rw [←y]; exact (s.ok pr exc).2.1
  · rcases w with y|⟨d,md,y⟩
    · rw [y]; exact src_ok pr n17 o c mc
    · obtain ⟨p,s⟩ := r.step d md; rw [←y]; exact (s.ok pr exc).2.2

/-! ### Switches -/
/-- a good switch: straight edges in the list, alternatives legal -/
structure SwOk (hn : 0<n) (P : List (Word n)) (s : Sw Z) : Prop where
  ab : Near P (zw n s.a) (zw n s.b)
  cd : Near P (zw n s.c) (zw n s.d)
  a : Ev P s.a
  b : Od P s.b
  c : Ev P s.c
  d : Od P s.d
  ad : OrbAdj hn (zw n s.a) (zw n s.d)
  cb : OrbAdj hn (zw n s.c) (zw n s.b)
theorem Saf.cast {X' : Z} (h : Saf hn X) (e : X=X') : Saf hn X' := e ▸ h

macro "ev4" : tactic => `(tactic| (first | apply ev_of | apply od_of) <;> first | assumption | (simp only [odds,List.sum_cons,List.sum_nil] <;> omega))

theorem sw_sig (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) : SwOk hn P (sig n) := by
  have a := w_siga n mm hn n17 o
  have b := w_sigb n mm hn n17 o
  have c := w_sigc n mm hn n17 o
  have d := w_sigd n mm hn n17 o
  have ma := a.mem pr; have mb := b.mem pr; have mc := c.mem pr; have md := d.mem pr
  have g : GrayStep (tagL [n-9,3,2,1,1,2]) (tagL [n-9,3,2,4]) := gray_clr2 c.1 d.1 rfl (by simp [lastO])
  refine ⟨(near_gray pr b a (gray_clr2 b.1 a.1 rfl (by simp [lastO]))).symm,near_gray pr c d g,?_,?_,?_,?_,a_Sad n mm hn n17 o,a_Scb n mm hn n17 o⟩ <;> 
    unfold sig <;> ev4
theorem sw_msw (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) : SwOk hn P (msw n) := by
  have f := f_t1eM n mm hn n17 o
  have a := f.lo
  have b := w_mb n mm hn n17 o
  have c := w_mc n mm hn n17 o
  have d := f.hi
  have ma := a.mem pr; have mb := b.mem pr; have mc := c.mem pr; have md := d.mem pr
  have g : GrayStep (tagL [n-12,2,1,1,3,1,1,1,1,1]) (tagL [n-12,2,1,1,3,1,1,3]) := gray_clr c.1 d.1 rfl (by simp [lastO])
  refine ⟨(near_gray pr b a (gray_clr b.1 a.1 rfl (by simp [lastO]))).symm,near_gray pr c d g,?_,?_,?_,?_,a_Mad n mm hn n17 o,a_Mcb n mm hn n17 o⟩ <;> 
    simp only [msw,mHi,mLo] <;> ev4
theorem sw_rsw (exc : Exc n P) {h : Nat} (n17 : 17≤n) (o : n=2*mm+1) (h1 : 3≤h) (h2 : n=6*h+3) : SwOk hn P (rsw (2*h)) := by
  have e := exc (2*h) (by omega)
  have ma := e.caa_cab.left; have mb := e.caa_cab.right; have mc := e.cba_cbb.right; have md := e.cba_cbb.left
  refine ⟨e.caa_cab,e.cba_cbb.symm,?_,?_,?_,?_,a_Rad n mm h hn n17 o h1 h2,a_Rcb n mm h hn n17 o h1 h2⟩ <;>
    simp only [rsw,wCAA,wCAB,wCBB,wCBA] at * <;> ev4
theorem sw_lam (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) {c : Nat} (c2 : 2≤c) (cm : c+1≤mm) : SwOk hn P (lam n c) := by
  have b := (w_xm n mm (c-1) hn n17 o (by omega) (by omega)).cast (X':=[n-2-c,1,c-1,2]) (by zeq)
  have c' := (w_lc n mm c hn n17 o (by omega) (by omega)).cast (X':=[n-3-c,2,c-1,2]) (by zeq)
  have mb := b.mem pr; have mc := c'.mem pr
  by_cases e : c=2
  · subst e
    have a := w_la2 n mm hn n17 o
    have d := w_ld2 n mm hn n17 o
    have ma := a.mem pr; have md := d.mem pr
    unfold lam
    refine ⟨(near_gray pr b a (gray_clr2 b.1 a.1 (by simp [clr2]; omega) (by simp [lastO]))).symm,
      near_gray pr c' d (gray_clr2 c'.1 d.1 (by simp [clr2]; omega) (by simp [lastO])),?_,?_,?_,?_,
      a_L2 n mm hn n17 o,adjc (a_Lcb n mm 2 hn n17 o (by omega) (by omega)) (by zeq) (by zeq)⟩ <;>
      simp only [if_pos] <;> ev4
  · have a := (w_la n mm c hn n17 o (by omega) (by omega)).cast (X':=[n-2-c,1,c-2,3]) (by zeq)
    have d := (w_ld n mm c hn n17 o (by omega) (by omega)).cast (X':=[n-3-c,2,c-2,3]) (by zeq)
    have ma := a.mem pr; have md := d.mem pr
    unfold lam
    simp only [if_neg e]
    refine ⟨(near_gray pr b a (gray_clr2 b.1 a.1 (by simp [clr2]; omega) (by simp [lastO]))).symm,
      near_gray pr c' d (gray_clr2 c'.1 d.1 (by simp [clr2]; omega) (by simp [lastO])),?_,?_,?_,?_,
      adjc (a_Lad n mm c hn n17 o (by omega) (by omega)) (by zeq) (by zeq),
      adjc (a_Lcb n mm c hn n17 o (by omega) (by omega)) (by zeq) (by zeq)⟩ <;> ev4

theorem mem_switches (n17 : 17≤n) (o : n=2*mm+1) {s : Sw Z} (h : s∈switches n) :
    s=sig n ∨ s=msw n ∨ (∃ h, 3≤h ∧ n=6*h+3 ∧ s=rsw (2*h)) ∨ ∃ c, 2≤c ∧ c+1≤mm ∧ s=lam n c := by
  have hm : m n = mm := by unfold m; omega
  unfold switches at h
  rw [hm] at h
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at h
  rcases h with rfl|rfl|h|⟨i,l,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · right; right; left
    split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact ⟨n/6,by omega,by omega,by rw [h]; congr 1; omega⟩
    · simp at h
  · exact .inr (.inr (.inr ⟨i+2,by omega,by omega,rfl⟩))
theorem sw_ok (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) : ∀ s∈switches n, SwOk hn P s := by
  intro s hs
  rcases mem_switches n17 o hs with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · exact sw_sig pr n17 o
  · exact sw_msw pr n17 o
  · exact sw_rsw exc n17 o a b
  · exact sw_lam pr n17 o a b
theorem straight_ok (pr : Prot hn Q P) (exc : Exc n P) (n17 : 17≤n) (o : n=2*mm+1) :
    ∀ e ∈ straightArcs n, Near P e.1 e.2 ∧ Proper P e := by
  intro e he
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp he
  obtain ⟨s,ms,mz⟩ := List.mem_flatMap.mp mz
  have k := sw_ok pr exc n17 o s ms
  simp only [Sw.straight,List.mem_cons,List.not_mem_nil,or_false] at mz
  rcases mz with rfl|rfl
  · exact ⟨k.ab,k.a,k.b⟩
  · exact ⟨k.cd,k.c,k.d⟩
end
end Board4

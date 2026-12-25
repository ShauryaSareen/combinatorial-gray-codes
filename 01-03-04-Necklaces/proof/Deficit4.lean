import Bound4
/-! The deleted edges have exactly the incidences of the chain ends (field `deficit` of `Facts`). -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n mm : Nat} {hn : 0<n} {X Y : Z} {Q P : List (Word n)}

/-- `w_c`, weight 2 -/
def wc (n c : Nat) : Z := if c=0 then [n-2,2] else [n-2-c,1,c,1]
/-- the word before `w_{i+1}` -/
def xm' (n i : Nat) : Z := if i=0 then sigma n else xm n i
/-- the word of weight n-2 between `za x` and `zg x` -/
def tp (n x : Nat) : Z := if x=0 then [2,n-2] else if x%2=0 then [1,x,1,n-2-x] else [1,n-2-x,1,x]

macro "bt" : tactic => `(tactic| (simp [better,Opus03.loop] <;> omega))

section
variable (n17 : 17≤n) (o : n=2*mm+1)
include n17 o
theorem saf_xm' {i : Nat} (l : i+2≤mm) : Saf hn (xm' n i) := by
  unfold xm'; split
  · exact w_sigma n mm hn n17 o
  · exact (w_xm n mm i hn n17 o (by omega) (by omega)).cast (by zeq)
theorem saf_xp {c : Nat} (c1 : 1≤c) (l : c+1≤mm) : Saf hn (xp n c) :=
  (w_xp n mm c hn n17 o c1 (by omega)).cast (by zeq)
theorem saf_wc {c : Nat} (l : c+1≤mm) : Saf hn (wc n c) := by
  unfold wc; split
  · exact w_w0 n mm hn n17 o
  · exact (w_wc n mm c hn n17 o (by omega) (by omega)).cast (by zeq)
variable (pr : Prot hn Q P)
include pr
theorem link_e1 : Near P (zw n [n-1,1]) (zw n (wc n 0)) := by
  have a := w_e1 n mm hn n17 o
  have b := w_w0 n mm hn n17 o
  have g : GrayStep (tagL [n-1,1]) (tagL [n-2,2]) := gray_clr a.1 b.1 (by simp [clr]; omega) (by simp [lastO])
  exact near_gray pr a b g
theorem link_w0 : DD.Link (zw n (wc n 0)) (zw n (sigma n)) P := by
  have a := w_w0 n mm hn n17 o
  have b := w_sigma n mm hn n17 o
  have g : GrayStep (tagL [n-2,2]) (tagL [n-3,3]) := gray_clr2 a.1 b.1 (by simp [clr2]; omega) (by simp [lastO])
  exact link_dir pr a b g (show better true 0 [n-2,2] [n-3,3] by bt)
theorem link_xm {i : Nat} (l : i+2≤mm) : DD.Link (zw n (xm' n i)) (zw n (wc n (i+1))) P := by
  have a := saf_xm' (hn:=hn) n17 o l
  have b := saf_wc (hn:=hn) n17 o (c:=i+1) (by omega)
  have eb : wc n (i+1)=[n-3-i,1,i+1,1] := by unfold wc; rw [if_neg (by omega)]; zeq
  rw [eb] at b ⊢
  by_cases i0 : i=0
  · subst i0
    have ea : xm' n 0=[n-3,3] := rfl
    rw [ea] at a ⊢
    have g : GrayStep (tagL [n-3-0,1,0+1,1]) (tagL [n-3,3]) := gray_clr b.1 a.1 (by simp [clr]) (by simp [lastO])
    exact link_dir' pr b a g (by simp [better,Opus03.loop])
  · have ea : xm' n i=[n-3-i,1,i,2] := by unfold xm'; rw [if_neg i0]; rfl
    rw [ea] at a ⊢
    have g : GrayStep (tagL [n-3-i,1,i+1,1]) (tagL [n-3-i,1,i,2]) := gray_clr b.1 a.1 (by simp [clr]) (by simp [lastO])
    exact link_dir' pr b a g (by simp [better,Opus03.loop])
theorem link_xp {i : Nat} (l : i+2≤mm) : DD.Link (zw n (wc n (i+1))) (zw n (xp n (i+1))) P := by
  have a := saf_xp (hn:=hn) n17 o (c:=i+1) (by omega) (by omega)
  have b := saf_wc (hn:=hn) n17 o (c:=i+1) (by omega)
  have ea : xp n (i+1)=[n-4-i,2,i+1,1] := by unfold xp; zeq
  have eb : wc n (i+1)=[n-4-i+1,1,i+1,1] := by unfold wc; rw [if_neg (by omega)]; zeq
  rw [ea] at a ⊢; rw [eb] at b ⊢
  exact link_dir pr b a (gray_mid b.1 a.1) (by bt)

/-- weight n-2 with `b=2h` -/
theorem link_t0 : DD.Link (zw n (zg n 0)) (zw n (tp n 0)) P ∧ DD.Link (zw n (tp n 0)) (zw n (za n 0)) P := by
  refine ⟨prev0 pr n17 o,?_⟩
  have a := w_za0 n mm hn n17 o
  have b := w_t0 n mm hn n17 o
  have g : GrayStep (tagL [2,n-4,1,1]) (tagL [2,n-2]) := gray_clr a.1 b.1 (by low4) (by simp [lastO]; omega)
  exact link_dir' pr a b g (show better true 0 [2,n-2] [2,n-4,1,1] by bt)
theorem link_L {h : Nat} (h1 : 1≤h) (h2 : 2*h+5≤n) :
    DD.Link (zw n [1,2*h,1,n-2-2*h]) (zw n [1,2*h,1,n-4-2*h,1,1]) P := by
  have a := (w_tl n mm h hn n17 o h1 h2).cast (X':=[1,2*h,1,n-4-2*h,1,1]) (by zeq)
  have b := (w_t n mm h hn n17 o h1 (by omega)).cast (X':=[1,2*h,1,n-2-2*h]) (by zeq)
  have g : GrayStep (tagL [1,2*h,1,n-4-2*h,1,1]) (tagL [1,2*h,1,n-2-2*h]) := gray_clr a.1 b.1 (by low4) (by simp [lastO]; omega)
  exact link_dir' pr a b g (by bt)
theorem link_T : Near P (zw n [1,n-3,1,1]) (zw n [1,n-1]) := by
  have a := (w_t n mm (mm-1) hn n17 o (by omega) (by omega)).cast (X':=[1,n-3,1,1]) (by zeq)
  have b := w_eT n mm hn n17 o
  have g : GrayStep (tagL [1,n-3,1,1]) (tagL [1,n-1]) := gray_clr a.1 b.1 (by low4) (by simp [lastO]; omega)
  exact near_gray pr a b g

variable (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
include exc
/-- even `x`: `zg x , t , za x` in path order; odd `x`: `za x , t , zg x` -/
theorem links_even {x : Nat} (e : x%2=0) (l : x+1≤mm) :
    DD.Link (zw n (zg n x)) (zw n (tp n x)) P ∧ DD.Link (zw n (tp n x)) (zw n (za n x)) P := by
  by_cases x0 : x=0
  · subst x0; exact link_t0 n17 o pr
  obtain ⟨h,rfl⟩ : ∃ h, x=2*h := ⟨x/2,by omega⟩
  have et : tp n (2*h)=[1,2*h,1,n-2-2*h] := by unfold tp; rw [if_neg x0,if_pos e]
  rw [et,za_even (by omega)]
  refine ⟨?_,link_L n17 o pr (by omega) (by omega)⟩
  by_cases a : 6*h+5≤n
  · rw [zg_low (by omega) a]; exact prevLow pr n17 o (by omega) a
  by_cases b : n=6*h+3
  · rw [zg_mid (by omega) b]
    have := (exc (2*h) (by omega)).l6
    rwa [Opus05.wTop,Opus05.wBBB,show 2*(2*h)+1=n-2-2*h by omega] at this
  · rw [zg_hi (by omega) (by omega)]; exact prevHi pr n17 o (by omega) (by omega) (by omega)
omit exc in
theorem links_odd {x : Nat} (e : x%2=1) (l : x+1≤mm) :
    DD.Link (zw n (za n x)) (zw n (tp n x)) P ∧ (x≠1 → DD.Link (zw n (tp n x)) (zw n (zg n x)) P) := by
  obtain ⟨h,rfl⟩ : ∃ h, x=2*h+1 := ⟨x/2,by omega⟩
  have et : tp n (2*h+1)=[1,n-3-2*h,1,2*h+1] := by unfold tp; rw [if_neg (by omega),if_neg (by omega)]; zeq
  rw [et,za_odd,zg_odd]
  constructor
  · have := prevHi pr n17 o (h:=mm-1-h) (by omega) (by omega) (by omega)
    rwa [show [1,2*(mm-1-h)-2,1,1,1,n-2-2*(mm-1-h)]=[1,n-5-2*h,1,1,1,2*h+1] by zeq,
      show [1,2*(mm-1-h),1,n-2-2*(mm-1-h)]=[1,n-3-2*h,1,2*h+1] by zeq] at this
  · intro x1
    have := link_L n17 o pr (h:=mm-1-h) (by omega) (by omega)
    rwa [show [1,2*(mm-1-h),1,n-2-2*(mm-1-h)]=[1,n-3-2*h,1,2*h+1] by zeq,
      show [1,2*(mm-1-h),1,n-4-2*(mm-1-h),1,1]=[1,n-3-2*h,1,2*h-1,1,1] by zeq] at this
theorem near_za {x : Nat} (l : x+1≤mm) : Near P (zw n (tp n x)) (zw n (za n x)) := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · exact .inl (links_even n17 o pr exc e l).2
  · exact .inr (links_odd n17 o pr e l).1
theorem near_zg {x : Nat} (l : x+1≤mm) (x1 : x≠1) : Near P (zw n (tp n x)) (zw n (zg n x)) := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · exact .inr (links_even n17 o pr exc e l).1
  · exact .inl ((links_odd n17 o pr e l).2 x1)
end

/-! ### The list of deleted edges, outside end first -/
def dele (n mm : Nat) : List (Z × Z) :=
  (wc n 0,sigma n) :: ((List.range (mm-1)).map (fun i => (wc n (i+1),xm' n i)) ++
    ((List.range (mm-1)).map (fun i => (wc n (i+1),xp n (i+1))) ++
    ((List.range mm).map (fun x => (tp n x,za n x)) ++
    ((List.range mm).filter (fun x => x≠1)).map (fun x => (tp n x,zg n x)))))

theorem mem_dele {e : Z×Z} : e∈dele n mm ↔ e=(wc n 0,sigma n) ∨ (∃ i, i+2≤mm ∧ e=(wc n (i+1),xm' n i)) ∨
    (∃ i, i+2≤mm ∧ e=(wc n (i+1),xp n (i+1))) ∨ (∃ x, x+1≤mm ∧ e=(tp n x,za n x)) ∨
    ∃ x, x+1≤mm ∧ x≠1 ∧ e=(tp n x,zg n x) := by
  have r : ∀ i, i<mm-1 ↔ i+2≤mm := by intro i; omega
  simp only [dele,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,r,decide_eq_true_eq,Nat.lt_iff_add_one_le,and_assoc,eq_comm (a:=e)]

/-- what one deleted edge looks like -/
theorem dele_ok (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
    {e : Z×Z} (m : e∈dele n mm) : Near P (zw n e.1) (zw n e.2) ∧ ¬band 3 (zw n e.1) ∧ band 3 (zw n e.2) := by
  have exc' : Exc n P := fun x h => (exc x h).toExcTrace
  have w2 : ∀ {c}, c+1≤mm → ¬band 3 (zw n (wc n c)) := by
    intro c l; have := (saf_wc (hn:=hn) n17 o l).1.sum
    rw [band,weight_zw this]; unfold wc; split <;> simp [odds]
  have wt : ∀ {x}, x+1≤mm → ¬band 3 (zw n (tp n x)) := by
    intro x l
    have : (tp n x).sum=n := by unfold tp; split; simp; omega; split <;> simp <;> omega
    rw [band,weight_zw this]; unfold tp; split; simp [odds]; omega; split <;> simp [odds] <;> omega
  have od : ∀ {X : Z}, Saf hn X → 3≤odds X → odds X+3≤n → band 3 (zw n X) := by
    intro X s a b; rw [band,weight_zw s.1.sum]; omega
  rcases mem_dele.mp m with rfl|⟨i,l,rfl⟩|⟨i,l,rfl⟩|⟨x,l,rfl⟩|⟨x,l,x1,rfl⟩
  · exact ⟨.inl (link_w0 n17 o pr),w2 (c:=0) (by omega),od (w_sigma n mm hn n17 o) (by simp [sigma,odds]) (by simp [sigma,odds]; omega)⟩
  · refine ⟨.inr (link_xm n17 o pr l),w2 (by omega),od (saf_xm' n17 o l) ?_ ?_⟩ <;>
      (unfold xm'; split <;> simp [odds,sigma,xm] <;> omega)
  · refine ⟨.inl (link_xp n17 o pr l),w2 (by omega),od (saf_xp n17 o (by omega) (by omega)) ?_ ?_⟩ <;>
      (simp [odds,xp] <;> omega)
  · exact ⟨near_za n17 o pr exc l,wt l,(ev_za pr n17 o l).2.1⟩
  · exact ⟨near_zg n17 o pr exc l x1,wt l,(ev_zg pr exc' n17 o l x1).2.1⟩

/-- every path edge leaving the band is on the list -/
theorem dele_all (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
    {u v : Word n} (nr : Near P u v) (bu : ¬band 3 u) (bv : band 3 v) : ∃ e∈dele n mm, zw n e.1=u ∧ zw n e.2=v := by
  have S := Opus02.spansP pr
  have nd := nodupP pr
  have adj : OrbAdj hn u v := by
    obtain ⟨_,_,r⟩ := pr.path
    rcases nr with ⟨a,b,e⟩|⟨a,b,e⟩
    · exact r.walk u v a b e
    · exact OrbAdj.symm _ _ (r.walk v u a b e)
  have w := adj_weight adj
  have le : weight u≤n := by unfold weight; simpa using List.length_filter_le u (List.finRange n)
  have w' : weight u=2 ∨ weight u=n-2 := by unfold band at bu bv; omega
  have fin : ∀ {e f : Z×Z} , e∈dele n mm → f∈dele n mm → zw n e.1=u → zw n f.1=u → zw n e.2≠zw n f.2 →
      ∃ e∈dele n mm, zw n e.1=u ∧ zw n e.2=v := by
    intro e f me mf a b ne
    have x := (dele_ok pr n17 o exc me).1; have y := (dele_ok pr n17 o exc mf).1
    rw [a] at x; rw [b] at y
    rcases near_two nd x y ne nr with z|z
    · exact ⟨e,me,a,z.symm⟩
    · exact ⟨f,mf,b,z.symm⟩
  rcases w' with w2|w2
  · have c2 : ∃ c, c+1≤mm ∧ zw n (wc n c)=u := by
      rcases light2 hn n17 (by omega) w2 with e|⟨c,c1,l,e⟩
      · exact ⟨0,by omega,(listed_eq S.1 nr.left ((saf_wc (c:=0) n17 o (by omega)).mem pr) e).symm⟩
      · refine ⟨c,by omega,(listed_eq S.1 nr.left ((saf_wc n17 o (by omega)).mem pr) ?_).symm⟩
        rw [e,wc,if_neg (by omega)]
    obtain ⟨c,l,rfl⟩ := c2
    by_cases c0 : c=0
    · subst c0
      have ne : zw n [n-1,1]≠zw n (sigma n) := by
        intro e
        have := zw_inj hn (w_e1 n mm hn n17 o).1 (w_sigma n mm hn n17 o).1 e
        simp at this
      rcases near_two nd (link_e1 n17 o pr).symm (.inl (link_w0 n17 o pr)) ne nr with z|z
      · exfalso
        rw [z,band,weight_zw (w_e1 n mm hn n17 o).1.sum] at bv; simp [odds] at bv
      · exact ⟨(wc n 0,sigma n),mem_dele.mpr (.inl rfl),rfl,z.symm⟩
    obtain ⟨i,rfl⟩ : ∃ i, c=i+1 := ⟨c-1,by omega⟩
    refine fin (mem_dele.mpr (.inr (.inl ⟨i,by omega,rfl⟩))) (mem_dele.mpr (.inr (.inr (.inl ⟨i,by omega,rfl⟩)))) rfl rfl ?_
    intro e
    have := zw_inj hn (saf_xm' (hn:=hn) n17 o (by omega)).1 (saf_xp (hn:=hn) n17 o (by omega) (by omega)).1 e
    unfold xm' xp sigma xm at this; split at this <;> simp at this
  · have c2 : ∃ x, x+1≤mm ∧ zw n (tp n x)=u := by
      rcases heavy2 hn n17 (by omega) w2 with e|⟨h,c1,l,e⟩
      · exact ⟨0,by omega,(listed_eq S.1 nr.left (near_za n17 o pr exc (x:=0) (by omega)).left e).symm⟩
      · by_cases q : 2*h+1≤mm
        · refine ⟨2*h,by omega,(listed_eq S.1 nr.left (near_za n17 o pr exc (by omega)).left ?_).symm⟩
          rw [e,tp,if_neg (by omega),if_pos (by omega)]
        · refine ⟨n-2-2*h,by omega,(listed_eq S.1 nr.left (near_za n17 o pr exc (by omega)).left ?_).symm⟩
          rw [e,tp,if_neg (by omega),if_neg (by omega)]; congr 2; zeq
    obtain ⟨x,l,rfl⟩ := c2
    have hza : (tp n x,za n x)∈dele n mm := mem_dele.mpr (.inr (.inr (.inr (.inl ⟨x,l,rfl⟩))))
    by_cases x1 : x=1
    · subst x1
      have a := link_T n17 o pr
      have et : tp n 1=[1,n-3,1,1] := by unfold tp; rw [if_neg (by omega),if_neg (by omega)]; zeq
      have b := near_za n17 o pr exc l
      have bz := (dele_ok pr n17 o exc hza).2.2
      have wT : ¬band 3 (zw n [1,n-1]) := by
        rw [band,weight_zw (w_eT n mm hn n17 o).1.sum]; simp [odds]; omega
      rw [et] at b nr
      rcases near_two nd a b (fun e => wT (by rw [e]; exact bz)) nr with z|z
      · exact absurd (z ▸ bv) wT
      · exact ⟨_,hza,rfl,z.symm⟩
    refine fin hza (mem_dele.mpr (.inr (.inr (.inr (.inr ⟨x,l,x1,rfl⟩))))) rfl rfl ?_
    intro e
    rcases Nat.mod_two_eq_zero_or_one x with q|q
    · obtain ⟨a,b⟩ := links_even n17 o pr exc q l
      rw [e] at b; exact link_asymm nd a b
    · obtain ⟨a,b⟩ := links_odd n17 o pr q l
      have b := b x1
      rw [e] at a; exact link_asymm nd a b
end Board4

import Fill
import CellOffset
/-! F1-08. The tour. -/
namespace Assemble
open DD RowPair LocalCube Growth Select
open RowCell hiding put put_row put_per put_height
open scoped Classical
variable {m p r s q i j t K : Nat} {x y z u v w a b c d e X Y D : W} {A B L T Q C : List W} {nxt : W → W}

/-- the chains exist for p^k ≥ 5 -/
theorem chain_exists (hp : Prime p) (po : p%2=1) (K : Nat) (m5 : 5≤p^K) (pm : p≤p^K) :
    ∃ C nxt, Chain (p^K) p C nxt := by
  have k := ctx hp po K
  obtain ⟨C,sys⟩ := cell_system hp po K
  have p3 : 3≤p := by have := hp.1; omega
  have cap : ∀ t, 2≤t → t≤4 → 2*t≤p*(p^K-t+1) := by
    intro t h2 h4
    by_cases p4 : 5≤p
    · exact Nat.le_trans (show 2*t≤5*(p^K-t+1) by omega) (Nat.mul_le_mul_right _ p4)
    have e : p=3 := by omega
    subst e
    have : 9≤3^K := by
      match K with
      | 0 => omega
      | 1 => omega
      | K+2 =>
        rw [Nat.pow_add]
        have : 1≤3^K := Nat.pow_pos (by omega)
        omega
    omega
  have ex : ∀ t, ∃ up : W → W, 2≤t → t≤4 → (∀ d∈C, height (p^K) p d+1=t → Per (up d) (p^K*p) ∧
      height (p^K) p (up d)=t ∧ ∃ r, r<p^K ∧ On (p^K) p (up d) r ∧ ¬On (p^K) p d r ∧
        SameCell (p^K) p d (jump (p^K) p r (up d))) ∧
      (∀ d∈C, ∀ e∈C, height (p^K) p d+1=t → height (p^K) p e+1=t →
      (∃ i, SameCell (p^K) p (R (up d) i) (up e)) → d=e) := by
    intro t
    by_cases h : 2≤t ∧ t≤4
    · obtain ⟨up,a⟩ := chain_up hp po sys h.1 (by omega) (cap t h.1 h.2)
      exact ⟨up,fun _ _ => a⟩
    exact ⟨id,fun a b => absurd ⟨a,b⟩ h⟩
  let up := fun t => Classical.choose (ex t)
  have hup := fun t => Classical.choose_spec (ex t)
  let U : W → W := fun c => up (height (p^K) p c+1) c
  have sU : ∀ c∈C, height (p^K) p c≤3 → Per (U c) (p^K*p) ∧ height (p^K) p (U c)=height (p^K) p c+1 ∧
      ∃ r, r<p^K ∧ On (p^K) p (U c) r ∧ SameCell (p^K) p c (jump (p^K) p r (U c)) := by
    intro c hc h3
    have := (sys.1 c hc).2
    obtain ⟨a,b,r,h1,h2,_,h4⟩ := (hup (height (p^K) p c+1) (by omega) (by omega)).1 c hc rfl
    exact ⟨a,b,r,h1,h2,h4⟩
  refine ⟨C,fun c => rep (p^K) p C (U c),sys,?_,?_⟩
  · intro c hc h3
    obtain ⟨a,b,r,h1,h2,h4⟩ := sU c hc h3
    obtain ⟨g1,g2⟩ := rep_spec sys a (by omega)
    exact ⟨g1,by rw [g2.height k,b],U c,r,g2,h1,h2,h4⟩
  intro c hc d hd h3 hh e
  obtain ⟨a,b,_⟩ := sU c hc h3
  obtain ⟨a',b',_⟩ := sU d hd (by omega)
  have := rep_rc k sys a a' (by omega) (by omega) e
  have h0 := (sys.1 c hc).2
  refine (hup (height (p^K) p c+1) (by omega) (by omega)).2 c hc d hd rfl (by omega) ?_
  have t := this.2
  simp only [U,←hh] at t
  exact t

theorem put_of_cell (k : Ctx m p) (cu : SameCell m p X u) (pw : Per w p) :
    SameCell m p (put m r w X) (put m r w u) := put_cell k.mp pw cu

theorem dem_per (k : Ctx m p) (pX : Per X (m*p)) {δ : Nat×W} (h : dem m p X δ) : Per δ.2 p := by
  rcases h.2 with h|h
  · have pr := row_per pX δ.1
    rcases h.2.2 with e|e <;> rw [e]
    · exact hop_per k.hp pr
    exact hop_per k.hp (mate_per k.hp k.po pr)
  exact h.2.2.1.1

theorem ear_of_cell (k : Ctx m p) (ch : Chain m p C nxt) (pY : Per Y (m*p)) (h5 : 5≤height m p Y)
    (t : CellPath m p Y x T) (w) : In T w ↔ rel m p C nxt Y w := by
  rw [cell_in k pY t]
  exact ⟨fun h => rel_rc k ch h (by omega),rel_high k ch h5⟩

theorem good (k : Ctx m p) (ch : Chain m p C nxt) (pm : p≤m) (m5 : 5≤m) :
    Good (rel m p C nxt) (dem m p) (tgt m) (ok m p C nxt) (fun Y => 4≤height m p Y) (m*p) := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,fun _ _ h => ⟨h.1,h.1,h.2.2.1,h.2.2.1,rfl⟩,fun _ _ h => rel_symm h,
    fun _ _ _ h g => rel_trans h g,fun v w i h => rel_trans h (rel_rc k ch (.rot h.2.1 i) h.2.2.2.1),?_,?_⟩
  · rintro X ⟨r,w⟩ u v ⟨cu,q,qm,_,oq,rfl,_⟩
    have h0 : 0<height m p X := height_pos.mpr ⟨q,qm,oq⟩
    exact ⟨rel_rc k ch (.of cu) h0,rel_rc k ch
      (.of (cell_trans k.hp k.po cu (turn_cell k.hp k.po k.mp qm cu.2.1))) h0⟩
  rintro X ⟨r,w⟩ u v hd ⟨cu,q,qm,qr,oq,rfl,ed,pw,en⟩
  simp only at qr ed pw en
  have rm : r<m := hd.1
  let Y := put m r w u
  have cY : SameCell m p (put m r w X) Y := put_of_cell k cu pw
  have pY : Per Y (m*p) := cY.2.1
  have oY : On m p Y q := by
    simp only [Y,On]; rw [put_other k.mp qm qr]; exact (cell_on k.hp k.po cu qm).mp oq
  have hY : 4≤height m p Y := by
    have ph := put_height (p:=p) (w:=w) (X:=u) k.mp rm
    rw [←cell_height k.hp k.po cu,←cell_on k.hp k.po cu rm] at ph
    change height m p Y+_=_ at ph
    rcases hd.2 with h|h
    · have h1 := h.1
      split at ph <;> omega
    have h1 : 4≤height m p X := by rcases h.1 with h|h <;> omega
    rw [if_neg h.2.1,if_pos h.2.2.1] at ph
    omega
  have e1 : Edge u Y (m*p) := put_edge k.mp rm cu.2.1 pw ed
  have pv : Per (turn m p q u) (m*p) := turn_per k.hp k.po k.mp cu.2.1 q
  have e2 : Edge (turn m p q Y) (turn m p q u) (m*p) := by
    rw [←put_turn k.mp qm qr]
    apply back
    apply put_edge k.mp rm pv pw
    rw [turn_row k.mp qm rm,if_neg (Ne.symm qr)]; exact ed
  have rY : rel m p C nxt (tgt m X (r,w)) Y := rel_rc k ch (.of cY) (by
    change 0<height m p (put m r w X)
    rw [cell_height k.hp k.po cY]; omega)
  by_cases h5 : 5≤height m p Y
  · obtain ⟨T,Φ,t,a,b⟩ := fill k ch pm pY h5 qm oY
    exact ⟨Y,T,Φ,hY,rY,⟨Y,_,t.1,e1,e2,cell_per t,cell_sep k (by omega) t,ear_of_cell k ch pY h5 t⟩,
      fun δ h _ => a δ h,fun δ ε h g _ _ ne => b δ ε h g ne⟩
  have h4 : height m p Y=4 := by omega
  obtain ⟨T,Q,e0,p1,p2,p3,p4,p5,p6⟩ := en h4
  obtain ⟨Φ,a,b⟩ := hub (C:=C) (nxt:=nxt) k pm pY h4 p1 e0
  exact ⟨Y,Q,Φ,hY,rY,⟨Y,_,p2,e1,e2,p3,p4,fun w => (p5 w).trans (rel_desc k ch pY h4)⟩,
    fun δ h _ => ⟨p6 _ _ (a δ h).1 (a δ h).2.1,(a δ h).2.2⟩,fun δ ε h g _ _ ne => b δ ε h g ne⟩

/-- A family of necklaces, closed under blocks and contacts and holding one cell of height ≥ 4, is everything. -/
theorem everything (k : Ctx m p) (ch : Chain m p C nxt) (m5 : 5≤m) {S : W → Prop}
    (whole : ∀ v w, S v → rel m p C nxt v w → S w)
    (contact : ∀ w, S w → ∃ X, 4≤height m p X ∧ rel m p C nxt X w ∧ ∀ δ, dem m p X δ → S (tgt m X δ))
    (top : S X) (hX : 4≤height m p X) (pX : Per X (m*p)) (pw : Per w (m*p)) (hw : 0<height m p w) : S w := by
  have rcS : ∀ {v w}, S v → RC m p v w → 0<height m p v → S w := fun h g h0 => whole _ _ h (rel_rc k ch g h0)
  -- the name X of a block of height ≥ 4, moved onto v
  have name : ∀ {v}, S v → 4≤height m p v → Per v (m*p) → ∃ X i, SameCell m p X (R v i) ∧
      ∀ δ, dem m p X δ → S (tgt m X δ) := by
    intro v sv h4 pv
    obtain ⟨X,x4,r,h⟩ := contact v sv
    have e := r.2.2.2.2
    rw [tp_high h4,tp_high x4] at e
    obtain ⟨_,i,c⟩ := (rep_rc k ch.sys r.1 pv r.2.2.1 (by omega) e).symm k
    exact ⟨X,i,cell_symm k.hp k.po c,h⟩
  have downward : ∀ {v r}, S v → 5≤height m p v → Per v (m*p) → r<m → On m p v r → S (jump m p r v) := by
    intro v r sv h5 pv rm o
    obtain ⟨X,i,c,h⟩ := name sv (by omega) pv
    obtain ⟨s,sm,sr,os,js⟩ := jump_move k pv rm i
    have os := os.mpr o
    have oX := (cell_on k.hp k.po c sm).mpr os
    have pj := jump_per k.hp k.mp pv r
    have hd : dem m p X (s,hop p (row m (R v i) s)) := by
      refine ⟨sm,.inl ⟨by rw [cell_height k.hp k.po c,height_rot k.hp k.mp pv]; exact h5,oX,?_⟩⟩
      rcases c.2.2 s sm with e|e
      · exact .inl (by rw [e])
      exact .inr (by rw [e])
    have t := h _ hd
    have cc := put_cell (r:=s) k.mp (hop_per k.hp (row_per c.2.1 s)) c
    rw [←jump_put k.mp sm,js] at cc
    have hh : 0<height m p (jump m p r v) := by
      have := put_height (p:=p) (w:=hop p (row m v r)) (X:=v) k.mp rm
      rw [←jump_put k.mp rm] at this
      split at this <;> omega
    have hh2 : height m p (tgt m X (s,hop p (row m (R v i) s)))=height m p (jump m p r v) := by
      rw [tgt,cell_height k.hp k.po cc,height_rot k.hp k.mp pj]
    exact rcS t ((RC.of cc).trans k ((RC.rot pj i).symm k)) (by omega)
  have upward : ∀ {v r}, height m p v=m → Per v (m*p) → r<m → ¬Active p (hop p (row m v r)) →
      S (jump m p r v) → S v := by
    intro v r hv pv rm off sj
    have pj := jump_per k.hp k.mp pv r
    have o : On m p v r := by
      apply Classical.byContradiction; intro n
      have := put_height (p:=p) (w:=single p) (X:=v) k.mp rm
      rw [if_neg n] at this
      have l : height m p (put m r (single p) v)≤m := by
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have a : Active p (single p) := (normalized k.hp k.po 0).1 |> fun h => by rwa [r0] at h
      rw [if_pos a] at this; omega
    have hj : height m p (jump m p r v)+1=m := by
      have := put_height (p:=p) (w:=hop p (row m v r)) (X:=v) k.mp rm
      rw [←jump_put k.mp rm,if_pos o,if_neg off] at this; omega
    obtain ⟨X,i,c,h⟩ := name sj (by omega) pj
    obtain ⟨s,sm,sr,os,js⟩ := jump_move k pv rm i
    have os := os.mpr o
    rw [←js] at c
    have rs : row m (jump m p s (R v i)) s=hop p (row m (R v i) s) := by rw [jump_row k.mp sm sm,if_pos rfl]
    have offs : ¬On m p (jump m p s (R v i)) s := by
      rw [js,on_rot k pj,sr]
      unfold On; rw [jump_row k.mp rm rm,if_pos rfl]; exact off
    have oX : ¬On m p X s := fun g => offs ((cell_on k.hp k.po c sm).mp g)
    have hd : dem m p X (s,row m (R v i) s) := by
      refine ⟨sm,.inr ⟨.inl ?_,oX,os,?_⟩⟩
      · rw [cell_height k.hp k.po c,js,height_rot k.hp k.mp pj]; exact hj
      have : row m (jump m p s (R v i)) s=row m X s := by
        rcases c.2.2 s sm with e|e
        · exact e
        rw [e]; exact mate_const oX
      rw [←this,rs]
    have t := h _ hd
    have cc := put_cell (r:=s) k.mp (show Per (row m (R v i) s) p from os.1) c
    rw [jump_put k.mp sm,put_put,put_self k.mp] at cc
    refine rcS t ((RC.of cc).trans k ((RC.rot pv i).symm k)) ?_
    rw [tgt,cell_height k.hp k.po cc,height_rot k.hp k.mp pv]; omega
  have le (v) : height m p v≤m := by
    have := List.length_filter_le (fun r => decide (On m p v r)) (List.range m)
    rwa [List.length_range] at this
  have gap : ∀ {Y}, height m p Y<m → ∃ r, r<m ∧ ¬On m p Y r := by
    intro Y hY
    apply Classical.byContradiction; intro n
    have : height m p Y=m := by
      unfold height activeRows
      rw [List.filter_eq_self.mpr]
      · simp
      intro r hr
      exact decide_eq_true (Classical.byContradiction fun g => n ⟨r,List.mem_range.mp hr,g⟩)
    omega
  -- climb by the chosen upward contacts
  have peak : ∀ l v, height m p v+l=m → S v → 4≤height m p v → Per v (m*p) →
      ∃ X, S X ∧ height m p X=m ∧ Per X (m*p) := by
    intro l
    induction l with
    | zero => intro v h sv _ pv; exact ⟨v,sv,h,pv⟩
    | succ l ih =>
      intro v h sv h4 pv
      obtain ⟨X,i,c,con⟩ := name sv h4 pv
      have hh : height m p X=height m p v := by rw [cell_height k.hp k.po c,height_rot k.hp k.mp pv]
      obtain ⟨r,rm,off⟩ := gap (Y:=X) (by omega)
      have pr := row_per c.1 r
      obtain ⟨w,aw,hw,_⟩ := hop_fibre k.hp k.po pr (Classical.byContradiction fun g => off ⟨pr,g⟩)
      have ex : ∃ δ, Up m p X δ := ⟨(r,w),rm,off,aw,hw⟩
      have up : Up m p X (rise m p X) := by rw [rise,dif_pos ex]; exact Classical.choose_spec ex
      have t := con _ ⟨up.1,.inr ⟨.inr ⟨by omega,rfl⟩,up.2⟩⟩
      have ph := put_height (p:=p) (w:=(rise m p X).2) (X:=X) k.mp up.1
      rw [if_neg up.2.1,if_pos up.2.2.1] at ph
      exact ih _ (by unfold tgt; omega) t (by unfold tgt; omega) (put_per k.mp c.1 up.2.2.1.1)
  obtain ⟨X,top,hX,pX⟩ := peak _ X (Nat.add_sub_of_le (le X)) top hX pX
  have onTop : ∀ {v}, height m p v=m → ∀ r, r<m → On m p v r := by
    intro v hv r rm
    apply Classical.byContradiction; intro n
    have := length_bound (A:=r::activeRows m p v) (B:=List.range m)
      (List.nodup_cons.mpr ⟨fun g => n (mem_active.mp g).2,active_nodup⟩) (by
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · simpa
        simpa using (mem_active.mp hx).1)
    simp only [List.length_cons,List.length_range] at this
    unfold height at hv; omega
  have putTop : ∀ {v r w}, height m p v=m → r<m → Active p w → height m p (put m r w v)=m := by
    intro v r w hv rm a
    have := put_height (p:=p) (w:=w) (X:=v) k.mp rm
    rw [if_pos (onTop hv r rm),if_pos a] at this; omega
  -- change one row of a top cell arbitrarily
  have change1 : ∀ {v r w}, S v → height m p v=m → Per v (m*p) → r<m → Per w p → S (put m r w v) := by
    intro v r w sv hv pv rm pw
    refine row_connected k.hp k.po (fun y => S (put m r y v)) ?_ ?_ (row_per pv r) pw
      (by change S (put m r (row m v r) v); rw [put_self k.mp]; exact sv)
    · intro y ay
      have pq := put_per (r:=r) k.mp pv ay.1
      have e : put m r (mate p y) v=turn m p r (put m r y v) := by
        rw [turn_put k.mp rm,put_same k.mp rm,put_put]
      have c := turn_cell k.hp k.po k.mp rm pq
      have h0 := putTop hv rm ay
      change S (put m r y v) ↔ S (put m r (mate p y) v)
      rw [e]
      exact ⟨fun h => rcS h (.of c) (by omega),fun h => rcS h (.of (cell_symm k.hp k.po c))
        (by rw [←cell_height k.hp k.po c]; omega)⟩
    intro y ay
    have pq := put_per (r:=r) k.mp pv ay.1
    have h0 := putTop hv rm ay
    have e : put m r (hop p y) v=jump m p r (put m r y v) := by
      rw [jump_put k.mp rm,put_same k.mp rm,put_put]
    have oy : On m p (put m r y v) r := by unfold On; rw [put_same k.mp rm]; exact ay
    change S (put m r y v) ↔ S (put m r (hop p y) v)
    rw [e]
    refine ⟨fun h => downward h (by omega) pq rm oy,fun h => ?_⟩
    by_cases a : Active p (hop p y)
    · have oj : On m p (jump m p r (put m r y v)) r := by
        unfold On; rw [jump_row k.mp rm rm,if_pos rfl,put_same k.mp rm]; exact a
      have hj : height m p (jump m p r (put m r y v))=m := by rw [←e]; exact putTop hv rm a
      have := downward h (by omega) (jump_per k.hp k.mp pq r) rm oj
      rwa [jump_jump k.hp k.mp rm oy oj] at this
    exact upward h0 pq rm (by rw [put_same k.mp rm]; exact a) h
  have tops : ∀ {Y}, Per Y (m*p) → height m p Y=m → S Y := by
    intro Y pY hY
    let mix : Nat → W := fun j i => if i%m<j then Y i else X i
    have mr (j r) (rm : r<m) : row m (mix j) r=if r<j then row m Y r else row m X r := by
      have a (l) : (r+m*l)%m=r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rm]
      funext l; simp only [row,mix,a]; split <;> rfl
    have pm (j) : Per (mix j) (m*p) := by
      apply per_of_rows k.mp; intro r rm; rw [mr j r rm]; split
      · exact row_per pY r
      exact row_per pX r
    have hm (j) : height m p (mix j)=m := by
      unfold height activeRows
      rw [List.filter_eq_self.mpr]
      · simp
      intro r hr
      have rm := List.mem_range.mp hr
      apply decide_eq_true
      unfold On; rw [mr j r rm]; split
      · exact onTop hY r rm
      exact onTop hX r rm
    have : ∀ j, j≤m → S (mix j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have : mix 0=X := by funext i; simp [mix]
        rw [this]; exact top
      | succ j ih =>
        intro jm
        have h := change1 (ih (by omega)) (hm j) (pm j) (show j<m by omega) (row_per pY j)
        have e : put m j (row m Y j) (mix j)=mix (j+1) := by
          apply word_ext k.mp; intro s sm
          rw [put_row k.mp sm,mr _ _ sm,mr _ _ sm]
          by_cases a : s=j
          · subst a; simp
          by_cases b : s<j
          · simp [a,b,show s<j+1 by omega]
          simp [a,b,show ¬s<j+1 by omega]
        rwa [e] at h
    have h := this m (Nat.le_refl _)
    have e : mix m=Y := by funext i; simp [mix,Nat.mod_lt _ k.mp]
    rwa [e] at h
  have high : ∀ l Y, height m p Y+l=m → 4≤height m p Y → Per Y (m*p) → S Y := by
    intro l
    induction l with
    | zero => intro Y h _ pY; exact tops pY h
    | succ l ih =>
      intro Y h h4 pY
      have ex : ∃ r, r<m ∧ ¬On m p Y r := by
        apply Classical.byContradiction; intro n
        have : height m p Y=m := by
          unfold height activeRows
          rw [List.filter_eq_self.mpr]
          · simp
          intro r hr
          exact decide_eq_true (Classical.byContradiction fun g => n ⟨r,List.mem_range.mp hr,g⟩)
        omega
      obtain ⟨r,rm,off⟩ := ex
      have pr := row_per pY r
      obtain ⟨w,aw,hw,_⟩ := hop_fibre k.hp k.po pr (Classical.byContradiction fun g => off ⟨pr,g⟩)
      have hh := put_height (p:=p) (w:=w) (X:=Y) k.mp rm
      rw [if_neg off,if_pos aw] at hh
      have pq := put_per (r:=r) k.mp pY aw.1
      have h1 := ih (put m r w Y) (by omega) (by omega) pq
      have := downward h1 (by omega) pq rm (by unfold On; rw [put_same k.mp rm]; exact aw)
      rwa [jump_put k.mp rm,put_same k.mp rm,hw,put_put,put_self k.mp] at this
  by_cases h4 : 4≤height m p w
  · have : height m p w≤m := by
      have := List.length_filter_le (fun r => decide (On m p w r)) (List.range m)
      rwa [List.length_range] at this
    exact high (m-height m p w) w (by omega) h4 pw
  -- below height four: climb the chain
  obtain ⟨a,b⟩ := rep_spec ch.sys pw hw
  obtain ⟨g1,g2⟩ := it_spec ch a (4-height m p w) (by rw [b.height k]; omega)
  have t4 := tp_height k ch pw hw (by omega)
  have pt := (ch.sys.1 _ g1).1
  have st : S (tp m p C nxt w) := high (m-4) _ (by omega) (by omega) pt
  refine whole _ _ st ⟨pt,pw,by omega,hw,?_⟩
  rw [tp_high (by omega)]
  exact rep_mem k ch.sys g1

/-- A closed walk through one block, with its reserved edges and one more edge, extends to all words. -/
theorem extend (k : Ctx m p) (ch : Chain m p C nxt) (pm : p≤m) (m5 : 5≤m)
    (fi : ∀ w, Per w (m*p) → (Full (m*p) w ↔ 0<height m p w)) {d : Nat} {Φ : Nat×W → W×W}
    (hX : 4≤height m p X) (l : Loop (m*p) d x L y) (cov : ∀ w, In L w ↔ rel m p C nxt X w)
    (res : ∀ δ, dem m p X δ → Occurs (Φ δ).1 (Φ δ).2 L ∧ ok m p C nxt X δ (Φ δ).1 (Φ δ).2)
    (inj : ∀ δ ε, dem m p X δ → dem m p X ε → δ≠ε → Φ δ≠Φ ε)
    (ia : In L a) (lab : LiveS d x L y a b) (free : ∀ δ, dem m p X δ → ¬Same a b (Φ δ).1 (Φ δ).2) :
    ∃ x' L' y', Loop (m*p) d x' L' y' ∧ LiveS d x' L' y' a b ∧ (∀ w∈L', Full (m*p) w) ∧
      ∀ w, Full (m*p) w → In L' w := by
  have ra := (cov a).mp ia
  have pX := ra.1
  have rX : rel m p C nxt X X := rel_trans ra (rel_symm ra)
  have s : State (rel m p C nxt) (dem m p) (tgt m) (ok m p C nxt)
      (fun Y => 4≤height m p Y) (m*p) d x L y (fun e => e=(X,Φ)) a b := by
    refine ⟨l,fun v w h r => (cov w).mpr (rel_trans ((cov v).mp h) r),?_,?_,?_,?_,?_,?_,ia,lab,?_⟩
    · rintro _ rfl; exact (cov X).mpr rX
    · rintro _ rfl; exact hX
    · intro w h; exact ⟨_,rfl,(cov w).mp h⟩
    · rintro _ _ rfl rfl _; rfl
    · rintro _ δ rfl hd _
      obtain ⟨o,h⟩ := res δ hd
      exact ⟨.inl ⟨0,.inl (by rw [r0,r0]; exact o)⟩,h⟩
    · rintro _ δ ε rfl hd he _ _ ne sm
      obtain ⟨h1,h2⟩ := same_occurs k.n0 l.per l.sep (res δ hd).1 (res ε he).1 sm
      exact inj δ ε hd he ne (Prod.ext h1 h2)
    rintro _ δ rfl hd _; exact free δ hd
  obtain ⟨x',L',y',l',lab',wh,sub,con⟩ := grow k.n0 (good k ch pm m5) s
  refine ⟨x',L',y',l',lab',?_,fun w hw =>
    everything k ch m5 wh con (sub X ((cov X).mpr rX)) hX pX hw.1 ((fi w hw.1).mp hw)⟩
  intro w hw
  obtain ⟨X',_,r,_⟩ := con w ⟨w,hw,0,r0 _⟩
  exact (fi w (l'.per w hw)).mpr r.2.2.2.1

/-- the closing edge of a long walk is not one of its other edges -/
theorem closing {n d : Nat} (n0 : 0<n) (l : Loop n d x L y) (len : 3≤L.length) (o : Occurs u v L) :
    ¬Same x y u v := by
  have nd := sep_nodup l.sep
  have hx := head l.trail
  have hy := last_mem l.trail
  obtain ⟨S,eS⟩ := trail_form l.trail
  obtain ⟨S',eS'⟩ := trail_last l.trail
  have xv : x≠v := by
    rintro rfl
    obtain ⟨A,B,e⟩ := o
    rw [eS] at e nd
    cases A with
    | nil => simp at e nd; grind
    | cons c A => simp at e nd; grind
  have key : ¬(x=u ∧ y=v) := by
    rintro ⟨rfl,rfl⟩
    obtain ⟨A,B,e⟩ := o
    have A0 : A=[] := by
      cases A with
      | nil => rfl
      | cons c A => rw [eS] at e nd; simp at e nd; grind
    subst A0
    have B0 : B=[] := by
      rcases List.eq_nil_or_concat B with h|⟨B',c,h⟩
      · exact h
      subst h
      rw [e] at eS' nd
      have : c=y := by
        have h : (x::y::B')++[c]=S'++[y] := by simpa using eS'
        exact List.singleton_inj.mp (List.append_inj' h rfl).2
      subst this
      simp at nd
    subst B0
    rw [e] at len; simp at len
  rintro ⟨i,j,⟨p,q⟩|⟨p,_⟩⟩
  · exact key ⟨sep_eq n0 l.per l.sep hx (occurs_mem o).1 p,sep_eq n0 l.per l.sep hy (occurs_mem o).2 q⟩
  exact xv (sep_eq n0 l.per l.sep hx (occurs_mem o).2 p)

theorem same_height (k : Ctx m p) (pa : Per a (m*p)) (pu : Per u (m*p)) (pv : Per v (m*p))
    (s : Same a b u v) : height m p a=height m p u ∨ height m p a=height m p v := by
  obtain ⟨i,j,⟨h,_⟩|⟨h,_⟩⟩ := s
  · left; rw [←height_rot k.hp k.mp pa i,h,height_rot k.hp k.mp pu]
  right; rw [←height_rot k.hp k.mp pa i,h,height_rot k.hp k.mp pv]

/-- Tours of offset zero through a chosen edge of any cell of height 1, 3 or at least 5. -/
theorem through {K : Nat} (hp : Prime p) (po : p%2=1) (m5 : 5≤p^K) (pm : p≤p^K)
    (pa : Per a (p^K*p)) (qm : q<p^K) (oq : On (p^K) p a q)
    (ha : 5≤height (p^K) p a ∨ height (p^K) p a=1 ∨ height (p^K) p a=3) :
    ∃ x L y, Loop (p^K*p) 0 x L y ∧ LiveS 0 x L y a (turn (p^K) p q a) ∧
      (∀ w∈L, Full (p^K*p) w) ∧ ∀ w, Full (p^K*p) w → In L w := by
  have k := ctx hp po K
  obtain ⟨C,nxt,ch⟩ := chain_exists hp po K m5 pm
  rcases ha with h5|ha
  · obtain ⟨T,Φ,t,A,B⟩ := fill k ch pm pa h5 qm oq
    have l : Loop (p^K*p) 0 a T (turn (p^K) p q a) :=
      ⟨t.1,by rw [r0]; exact back (turn_edge hp po k.mp qm pa oq),cell_per t,cell_sep k (by omega) t⟩
    have len := cell_length k pa t
    have : 2^5≤2^height (p^K) p a := Nat.pow_le_pow_right (by omega) h5
    exact extend k ch pm m5 (fun _ => full_iff hp) (by omega) l (ear_of_cell k ch pa h5 t) A B ⟨a,head t.1,0,r0 _⟩
      (.inr ⟨0,.inr ⟨(r0 _).symm,rfl⟩⟩) (fun δ hd => closing k.n0 l (by omega) (A δ hd).1)
  obtain ⟨u,s,T,L,e0,hu,sm,os,t,h1,h2,h3,h4,h5,i,hi⟩ := core_top k ch pa rfl ha qm oq
  have pu := h2 _ (head h1)
  obtain ⟨Φ,A,B⟩ := hub (C:=C) (nxt:=nxt) k pm pu hu t e0
  have l : Loop (p^K*p) 0 u L (turn (p^K) p s u) :=
    ⟨h1,by rw [r0]; exact back (turn_edge hp po k.mp sm pu os),h2,h3⟩
  have ia : In L a := by
    have : R a i∈L := by rcases hi with h|h; exact (occurs_mem h).1; exact (occurs_mem h).2
    exact ⟨_,this,undo_rot k.n0 pa i⟩
  refine extend k ch pm m5 (fun _ => full_iff hp) (by omega) l (fun w => (h4 w).trans (rel_desc k ch pu hu))
    (fun δ h => ⟨h5 _ _ (A δ h).1 (A δ h).2.1,(A δ h).2.2⟩) B ia ?_ ?_
  · rcases hi with h|h
    · exact .inl ⟨i,.inl h⟩
    exact .inr ⟨i,.inl h⟩
  intro δ hd sm
  have o := occurs_mem (A δ hd).1
  have c1 := (t.2.2 _).mp o.1
  have c2 := (t.2.2 _).mp o.2
  have := same_height k pa c1.2.1 c2.2.1 sm
  rw [←cell_height k.hp k.po c1,←cell_height k.hp k.po c2] at this
  omega

/-- a power of an odd prime is 1, 3 or at least 5 -/
theorem small_power (hp : Prime p) (po : p%2=1) : ∀ j, p^j=1 ∨ p^j=3 ∨ 5≤p^j
  | 0 => .inl rfl
  | 1 => by have := hp.1; rw [Nat.pow_one]; omega
  | j+2 => by
    have : 3≤p := by have := hp.1; omega
    have a := Nat.mul_le_mul this this
    have b : 1≤p^j := Nat.pow_pos (by omega)
    have c := Nat.mul_le_mul b a
    rw [Nat.pow_add,show p^2=p*p by rw [Nat.pow_succ,Nat.pow_one]]
    omega

theorem divisor (hp : Prime p) : ∀ K c, c ∣ p^K → ∃ j, c=p^j := by
  intro K
  induction K with
  | zero => intro c h; exact ⟨0,Nat.dvd_one.mp h⟩
  | succ K ih =>
    intro c h
    by_cases e : c=p^(K+1)
    · exact ⟨_,e⟩
    have l := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) h
    obtain ⟨b,hb⟩ := h
    rw [Nat.pow_succ] at hb e l
    exact ih c (Gray06E.proper_factor hp hb.symm (by omega))

/-- F1-07's hypothesis, for every divisor. -/
theorem keeps {K d : Nat} (hp : Prime p) (po : p%2=1) (m5 : 5≤p^K) (pm : p≤p^K) (d0 : 0<d)
    (dm : d ∣ p^K) : Keeps (p^K) p d := by
  have mp := pow_pos' hp K
  refine through hp po m5 pm (spot_per hp po mp) (by omega) (spot_last hp po mp) ?_
  rw [spot_height hp po mp d0 dm]
  obtain ⟨j,e⟩ := divisor hp K _ (Nat.div_dvd_of_dvd dm)
  rw [e]
  have := small_power hp po j
  omega

/-- Tours for every offset. -/
theorem every_tour {K a : Nat} (hp : Prime p) (po : p%2=1) (m5 : 5≤p^K) (pm : p≤p^K)
    (al : a<p^K*p) : PrimeTracks.Tour (p^K*p) a :=
  every_offset hp po (fun _ d0 dm => keeps hp po m5 pm d0 dm) al
end Assemble
#print axioms Assemble.every_tour

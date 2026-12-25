import Link4
import Cab4
/-! What precedes a band word on the path, and the descent to an earlier word. -/
open DD Flux
open DD.Blocks (tag Safe At)
open Opus03 (Valid strm tagL better)
open Attach (Via)
namespace Board4
variable {n mm : Nat} {hn : 0<n} {Q P : List (Word n)} {k : Nat×Nat} {p x y X Y : Z}

/-- the start of the piece whose addition comes from CBA -/
def u0 (x : Nat) : Z := [1,x-4,1,3,1,x,1,x-2,1,1]

/-- the possible predecessors of a band word -/
inductive Prev (hn : 0<n) (mm : Nat) (P : List (Word n)) (u v : Word n) : Prop
  | inner (b : band 3 u) (h : Via (boardT n P) u v)
  | root (h : v=zw n (sigma n))
  | xplus (c : Nat) (a : 1≤c) (b : c+1≤mm) (h : v=zw n (xp n c)) (hu : u=zw n (wc n c))
  | sink (k : Nat×Nat) (hk : k∈ids mm) (ne : ∀ h, k=(1,2*h) → n≠6*h+3) (h : v=zw n (cid n k).sink)
      (s : Saf hn (cid n k).sink) (a : Avoid n (cid n k).sink)
  | start (k : Nat×Nat) (p : Z) (e : Z×Z) (h : v=zw n e.1) (s : Saf hn e.1) (c : Cu n k p e.1 e.2) (a : (e.1,p)∈allAdds n)
      (q : Saf hn p ∨ p.length=12)
  | mcut (h : v=zw n (mHi n)) (hu : u=zw n (mLo n)) (b : band 3 u)
  | cba (x : Nat) (e : n=3*(x+1)) (h : v=zw n (wCBA x)) (hu : u=zw n (wABA x))

theorem prev (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
    {u v : Word n} (l : DD.Link u v P) (bv : band 3 v) : Prev hn mm P u v := by
  have nd := nodupP pr
  by_cases bu : band 3 u
  · by_cases c1 : (u,v)∈cutArcs n
    · obtain ⟨e,me,q⟩ := List.mem_map.mp c1
      obtain ⟨q1,q2⟩ := Prod.mk.inj q
      subst q1 q2
      obtain ⟨k,p,st,_,_⟩ := cut_entry (hn:=hn) n17 o me
      rcases st with st|⟨h,_,st,_⟩
      · rcases cu_dir n17 o st.cu with d|⟨d1,d2⟩
        · exfalso
          obtain ⟨i,A,B⟩ := DD.Blocks.positions l
          have := before pr st.st.hi st.st.lo d B A
          omega
        · rw [d1,d2]
          exact .mcut rfl rfl (by rw [←d1]; exact bu)
      · have e1 := st.eq; have len := st.len
        rw [e1]
        exact .cba (2*h) (by omega) rfl rfl
    · by_cases c2 : (v,u)∈cutArcs n
      · obtain ⟨e,me,q⟩ := List.mem_map.mp c2
        obtain ⟨q1,q2⟩ := Prod.mk.inj q
        obtain ⟨k,p,st,a,b⟩ := cut_entry (hn:=hn) n17 o me
        rcases st with st|⟨h,_,st,_⟩
        · exact .start k p e q1.symm st.st.lo st.cu a b
        · exfalso
          have e1 := st.eq; have len := st.len
          have := (exc (2*h) (by omega)).l4
          rw [e1] at q1 q2
          rw [q1,q2] at this
          exact link_asymm nd l this
      · exact .inner bu (via_near (facts_ok pr n17 o exc) (.inl l) bu bv c1 c2)
  · obtain ⟨e,me,e1,e2⟩ := dele_all pr n17 o exc (.inl l) bu bv
    subst e1 e2
    rcases mem_dele.mp me with rfl|⟨i,li,rfl⟩|⟨i,li,rfl⟩|⟨x,lx,rfl⟩|⟨x,lx,x1,rfl⟩
    · exact .root rfl
    · exact (link_asymm nd l (link_xm n17 o pr li)).elim
    · exact .xplus (i+1) (by omega) (by omega) rfl rfl
    · rcases Nat.mod_two_eq_zero_or_one x with ev|od
      · by_cases x0 : x=0
        · subst x0
          exact .sink (0,0) (mem_ids.mpr (.inl rfl)) (by intro h e; simp at e) rfl (w_za0 n mm hn n17 o) (av_za0 n17 o)
        obtain ⟨h,rfl⟩ : ∃ h, x=2*h := ⟨x/2,by omega⟩
        have s : Saf hn (za n (2*h)) := by
          rw [za_even (by omega)]; exact (w_tl n mm h hn n17 o (by omega) (by omega)).cast (by zeq)
        have a : Avoid n (za n (2*h)) := by rw [za_even (by omega)]; exact av_za n17 o (by omega) (by omega)
        by_cases h1 : h=1
        · subst h1
          exact .sink (1,3) (mem_ids.mpr (.inr (.inr (.inr ⟨3,by omega,by omega,rfl⟩)))) (by intro h e; simp at e; omega) rfl s a
        · have q : (cid n (2,2*h-1)).sink=za n (2*h) := by
            show (t2 n (2*h-1)).sink=_
            simp only [t2]; rw [if_neg (by omega)]; congr 1; omega
          exact .sink (2,2*h-1) (mem_ids.mpr (.inr (.inr (.inl ⟨2*h-1,by omega,by omega,rfl⟩)))) (by intro h e; simp at e)
            (by rw [q]) (by rw [q]; exact s) (by rw [q]; exact a)
      · exact (link_asymm nd l (links_odd n17 o pr od lx).1).elim
    · rcases Nat.mod_two_eq_zero_or_one x with ev|od
      · exact (link_asymm nd l (links_even n17 o pr exc ev lx).1).elim
      · obtain ⟨h,rfl⟩ : ∃ h, x=2*h+1 := ⟨x/2,by omega⟩
        have s : Saf hn (zg n (2*h+1)) := by
          rw [zg_odd]
          exact (w_tl n mm (mm-1-h) hn n17 o (by omega) (by omega)).cast (by zeq)
        have a : Avoid n (zg n (2*h+1)) := by rw [zg_odd]; exact av_zg n17 o (by omega) (by omega)
        by_cases h1 : h=1
        · subst h1
          exact .sink (1,5) (mem_ids.mpr (.inr (.inr (.inr ⟨5,by omega,by omega,rfl⟩)))) (by intro h e; simp at e; omega) rfl s a
        by_cases h2 : h=2
        · subst h2
          exact .sink (1,1) (mem_ids.mpr (.inr (.inr (.inr ⟨1,by omega,by omega,rfl⟩)))) (by intro h e; simp at e; omega) rfl s a
        · have q : (cid n (1,2*h+1)).sink=zg n (2*h+1) := by
            show (t1 n (2*h+1)).sink=_
            simp only [t1]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
          exact .sink (1,2*h+1) (mem_ids.mpr (.inr (.inr (.inr ⟨2*h+1,by omega,by omega,rfl⟩)))) (by intro h e; simp at e; omega)
            (by rw [q]) (by rw [q]; exact s) (by rw [q]; exact a)

/-- both ends of an addition are listed band words -/
theorem add_ends (F : Facts hn P) {a b : Z} (h : (a,b)∈allAdds n) :
    (zw n a∈P ∧ band 3 (zw n a)) ∧ (zw n b∈P ∧ band 3 (zw n b)) := by
  have := (F.addOk _ (List.mem_map.mpr ⟨_,h,rfl⟩)).2
  exact ⟨⟨this.1.1,this.1.2.1⟩,⟨this.2.1,this.2.2.1⟩⟩

theorem xp_lam (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1)
    (exc : ∀ x, n=3*(x+1) → Chain5 n x P) {c : Nat} (c2 : 2≤c) (cm : c+1≤mm) :
    Via (boardT n P) (zw n (xp n c)) (zw n [n-2-c,1,c-1,2]) := by
  have a := saf_xp (hn:=hn) n17 o (c:=c) (by omega) cm
  have sw := sw_lam (hn:=hn) pr n17 o c2 cm
  have b : Saf hn [n-3-c,2,c-1,2] := (w_lc n mm c hn n17 o (by omega) (by omega)).cast (by zeq)
  have ea : xp n c=[n-3-c,2,c,1] := rfl
  rw [ea] at a ⊢
  have g : GrayStep (tagL [n-3-c,2,c,1]) (tagL [n-3-c,2,c-1,2]) := gray_clr a.1 b.1 (by simp [clr]; omega) (by simp [lastO])
  have ba : band 3 (zw n [n-3-c,2,c,1]) := by rw [band,weight_zw a.1.sum]; simp [odds]; omega
  have bb : band 3 (zw n [n-3-c,2,c-1,2]) := sw.c.2.1
  have nc := not_cut_light (Y:=[n-3-c,2,c-1,2]) n17 o a.1 (by simp [odds])
  have v1 := via_near (facts_ok pr n17 o exc) (near_gray pr a b g) ba bb nc.1 nc.2
  have v2 := (via_sw (P:=P) ((sw_mem o).2.2.1 c c2 cm)).2.2.2
  exact v1.join v2

/-- **Descent.** -/
theorem descend (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
    {j : Nat} {v : Word n} (V : At P j v) (bv : band 3 v) :
    v=zw n (sigma n) ∨ v=zw n (xp n 1) ∨ (∃ h, 3≤h ∧ n=6*h+3 ∧ v=zw n (u0 (2*h))) ∨
      ∃ i w, i<j ∧ At P i w ∧ band 3 w ∧ Via (boardT n P) v w := by
  have F := facts_ok pr n17 o exc
  have nd := nodupP pr
  have j0 : 0<j := by
    apply Nat.pos_of_ne_zero; rintro rfl
    cases h : P with
    | nil => subst h; have := V.lt; simp at this
    | cons a l => subst h; obtain ⟨_,e⟩ := V; simp at e; exact F.first a l rfl (e ▸ bv)
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  obtain ⟨uu,U⟩ : ∃ uu, At P i uu := ⟨_,by have := V.lt; omega,rfl⟩
  have l := U.next V
  -- a forward addition
  have fwd : ∀ {X p : Z}, v=zw n X → Saf hn X → (X,p)∈allAdds n → Saf hn p → better true 0 p X →
      ∃ i' w, i'<i+1 ∧ At P i' w ∧ band 3 w ∧ Via (boardT n P) v w := by
    intro X p e s m sp b
    subst e
    have q := (add_ends F m).2
    obtain ⟨i',I⟩ := at_of q.1
    exact ⟨i',_,before pr sp s b I V,I,q.2,via_add m⟩
  cases prev pr n17 o exc l bv with
  | inner b h => exact .inr (.inr (.inr ⟨i,_,by omega,U,b,h.rev⟩))
  | root h => exact .inl h
  | xplus c a b h hu =>
    by_cases c1 : c=1
    · subst c1; exact .inr (.inl h)
    refine .inr (.inr (.inr ?_))
    have e : xm' n (c-1)=[n-2-c,1,c-1,2] := by unfold xm'; rw [if_neg (by omega)]; unfold xm; zeq
    have lx := link_xm n17 o pr (i:=c-1) (by omega)
    rw [e,show c-1+1=c by omega,←hu] at lx
    obtain ⟨i',e',I⟩ := link_at nd lx U
    have s : Saf hn [n-2-c,1,c-1,2] := by rw [←e]; exact saf_xm' n17 o (by omega)
    refine ⟨i',_,by omega,I,?_,?_⟩
    · rw [band,weight_zw s.1.sum]; simp [odds]; omega
    · rw [h]; exact xp_lam pr n17 o exc (by omega) b
  | sink k hk ne h s a =>
    obtain ⟨u,m,su,b⟩ := sink_entry (hn:=hn) n17 o hk ne
    exact .inr (.inr (.inr (fwd h s m su b)))
  | start k p e h s c a q =>
    have key : (∃ h, 3≤h ∧ n=6*h+3 ∧ p=wCBA (2*h) ∧ e.1=[1,2*h-4,1,3,1,2*h,1,2*h-2,1,1]) ∨ (Saf hn p ∧ better true 0 p e.1) := by
      rcases q with q|q
      · rcases cu_fwd n17 o c with f|f
        · exact .inr ⟨q,f⟩
        · exact .inl f
      · exact .inl (cu_p12 n17 o c q)
    rcases key with ⟨h',h1,h2,_,h3⟩|⟨h1,h2⟩
    · exact .inr (.inr (.inl ⟨h',h1,h2,by rw [h,h3]; rfl⟩))
    · exact .inr (.inr (.inr (fwd h s a h1 h2)))
  | mcut h hu b =>
    refine .inr (.inr (.inr ⟨i,_,by omega,U,b,?_⟩))
    rw [h,hu]; exact (via_sw (P:=P) (sw_mem o).2.1).2.2.1.rev
  | cba x e h hu =>
    have E := exc x e
    obtain ⟨i1,e1,I1⟩ := link_at nd (hu ▸ E.l3) U
    obtain ⟨i2,e2,I2⟩ := link_at nd E.l2 I1
    refine .inr (.inr (.inr ⟨i2,_,by omega,I2,?_,?_⟩))
    · obtain ⟨h',a,b⟩ : ∃ h', 3≤h' ∧ x=2*h' := ⟨x/2,by omega,by omega⟩
      subst b
      exact (sw_rsw (hn:=hn) (fun x h => (exc x h).toExcTrace) n17 o a (by omega)).a.2.1
    · rw [h]; exact (via_sw (P:=P) ((sw_mem o).2.2.2 x e)).2.2.1.rev

/-- **No start in an interval gives one piece.** -/
theorem interval_one (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P)
    {A B : Z} (hA : Saf hn A) (hB : Saf hn B) (off : ∀ X, Avoid n X → Off X A B) (ab : better true 0 A B)
    (cb : ∀ x, 6≤x → n=3*(x+1) → B=wCAB x ∨ better true 0 B (wCAB x)) (bB : band 3 (zw n B)) :
    Via (boardT n P) (zw n A) (zw n B) := by
  have nd := nodupP pr
  obtain ⟨a,IA⟩ := at_of (hA.mem pr)
  obtain ⟨b,IB⟩ := at_of (hB.mem pr)
  have lab := before pr hA hB ab IA IB
  have no : ∀ {j : Nat} {X : Z}, a<j → j≤b → At P j (zw n X) → Saf hn X → Avoid n X → False := by
    intro j X l1 l2 J s av
    exact off X av ⟨after' pr hA s IA J l1,after pr s hB J IB l2⟩
  have go : ∀ d j v, j+d=b → a≤j → At P j v → band 3 v ∧ Via (boardT n P) v (zw n B) := by
    intro d
    induction d with
    | zero =>
      intro j v e _ J
      obtain rfl : j=b := by omega
      rw [J.uniq IB]; exact ⟨bB,.stay _⟩
    | succ d ih =>
      intro j v e aj J
      obtain ⟨v',J'⟩ : ∃ v', At P (j+1) v' := ⟨_,by have := IB.lt; omega,rfl⟩
      obtain ⟨b1,v1⟩ := ih (j+1) _ (by omega) (by omega) J'
      cases prev pr n17 o exc (J.next J') b1 with
      | inner b h => exact ⟨b,h.join v1⟩
      | root h => exact (no (by omega) (by omega) (h ▸ J') (w_sigma n mm hn n17 o) (av_sigma n17 o)).elim
      | xplus c c1 c2 h _ => exact (no (by omega) (by omega) (h ▸ J') (saf_xp n17 o c1 c2) (av_xp n17 o c1 c2)).elim
      | sink k hk ne h s av => exact (no (by omega) (by omega) (h ▸ J') s av).elim
      | start k p e h s c _ _ => exact (no (by omega) (by omega) (h ▸ J') s (cu_avoid n17 o c)).elim
      | mcut h _ _ => exact (no (by omega) (by omega) (h ▸ J') (f_t1eM n mm hn n17 o).hi (av_mhi n17 o)).elim
      | cba x ex h _ =>
        exfalso
        have E := exc x ex
        rw [h] at J'
        obtain ⟨i1,e1,I1⟩ := link_at nd E.l4 J'
        obtain ⟨i2,e2,I2⟩ := link_at nd E.l3 I1
        obtain ⟨i3,e3,I3⟩ := link_at nd E.l2 I2
        obtain ⟨i4,e4,I4⟩ := link_at nd E.l1 I3
        rcases cb x (by omega) ex with q|q
        · have := (q ▸ IB).posEq I4 nd; omega
        · obtain ⟨h',a',b'⟩ : ∃ h', 3≤h' ∧ x=2*h' := ⟨x/2,by omega,by omega⟩
          subst b'
          have sC : Saf hn (wCAB (2*h')) := saf_CAB n17 o a' (by omega)
          have := before pr hB sC q IB I4
          omega
  exact (go (b-a) a _ (by omega) (Nat.le_refl _) IA).2
end Board4

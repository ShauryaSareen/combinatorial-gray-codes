import Exc4
/-! The words of weights 2 and n-2, and their two neighbours in `P`, in path order. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z} {Q P : List (Word n)}

/-! ### Positions -/
theorem better_ne : ∀ (X : Z) (k i o : Nat), ¬ Opus03.loop False k i o X X := by
  intro X
  induction X with
  | nil => intro k i o; cases k <;> simp [Opus03.loop]
  | cons a X ih => intro k i o; cases k <;> simp [Opus03.loop,ih]
theorem Saf.kept (h : Saf hn X) : Opus02.Kept (n:=n) (DD.Blocks.keep []) (strm hn (tagL X)) :=
  Opus02.keptSafe h.2 (DD.Blocks.retained.mpr ⟨_,.inr h.2,rfl⟩)
theorem lt_of (hX : Valid n X) (hY : Valid n Y) (b : better true 0 X Y) :
    strm hn (tagL Y) ≺ strm hn (tagL X) := by
  have w : better false 0 X Y := by
    revert b; unfold better
    have : ∀ (X Y : Z) (p : Prop) (k i o : Nat), Opus03.loop False k i o X Y → Opus03.loop p k i o X Y := by
      intro X
      induction X with
      | nil => intro Y p k i o h; cases k <;> simp [Opus03.loop] at h
      | cons a X ih =>
        intro Y p k i o h
        cases Y with
        | nil => cases k <;> simp [Opus03.loop] at h
        | cons b Y =>
          cases k with
          | zero => simp [Opus03.loop] at h
          | succ k =>
            rw [Opus03.loop] at h ⊢
            exact h.imp id (fun q => ⟨q.1,ih _ _ _ _ _ q.2⟩)
    intro h
    exact this _ _ _ _ _ _ (by simpa using h)
  refine ((Opus03.better_iff hn hX hY).mp w).strict ?_
  intro e
  have : X=Y := zw_inj hn hX hY (by rw [zw_tag hn hX,zw_tag hn hY,e])
  subst this
  unfold better at b
  exact better_ne _ _ _ _ (by simpa using b)
/-- earlier in `Q` is earlier in `P` for words outside the repairs -/
theorem before (pr : Prot hn Q P) (hX : Saf hn X) (hY : Saf hn Y) (b : better true 0 X Y) {i j : Nat}
    (A : DD.Blocks.At P i (zw n X)) (B : DD.Blocks.At P j (zw n Y)) : i<j := by
  rw [zw_tag hn hX.1] at A
  rw [zw_tag hn hY.1] at B
  exact hX.kept.before hY.kept pr (lt_of hX.1 hY.1 b) A B
theorem nodupP (pr : Prot hn Q P) : P.Nodup := DD.nodup_map (Opus02.spansP pr).1
theorem link_dir (pr : Prot hn Q P) (hX : Saf hn X) (hY : Saf hn Y) (g : GrayStep (tagL X) (tagL Y)) 
    (b : better true 0 X Y) : DD.Link (zw n X) (zw n Y) P := by
  rcases near_gray pr hX hY g with l|l
  · exact l
  obtain ⟨i,u,v⟩ := DD.Blocks.positions l
  have := before pr hX hY b v u
  omega
theorem link_dir' (pr : Prot hn Q P) (hX : Saf hn X) (hY : Saf hn Y) (g : GrayStep (tagL X) (tagL Y)) 
    (b : better true 0 Y X) : DD.Link (zw n Y) (zw n X) P := by
  rcases near_gray pr hX hY g with l|l
  · obtain ⟨i,u,v⟩ := DD.Blocks.positions l
    have := before pr hY hX b v u
    omega
  · exact l

/-! ### Run lists of arbitrary words -/
theorem split_true : ∀ l : List Bool, true∈l → ∃ a k, l=a++true::List.replicate k false
  | [], h => by simp at h
  | b::l, h => by
    by_cases q : true∈l
    · obtain ⟨a,k,e⟩ := split_true l q; exact ⟨b::a,k,by rw [e]; rfl⟩
    · have hb : b=true := by rcases List.mem_cons.mp h with h|h; exact h.symm; exact absurd h q
      refine ⟨[],l.length,?_⟩
      rw [hb,List.nil_append]; congr 1
      exact List.eq_replicate_iff.mpr ⟨rfl,fun c m => by cases c; rfl; exact absurd m q⟩
theorem runs_list : ∀ l : List Bool, ∃ z o s, spell (z::o::s)=l++[true] ∧ 0<o ∧ Opus03.Order.Pos s ∧ s.length%2=0
  | [] => ⟨0,1,[],by simp [spell],by omega,by simp [Opus03.Order.Pos],rfl⟩
  | b::l => by
    obtain ⟨z,o,s,e,o0,p,ev⟩ := runs_list l
    cases b with
    | false => exact ⟨z+1,o,s,by rw [List.cons_append,←e]; simp [spell,List.replicate_succ],o0,p,ev⟩
    | true =>
      cases z with
      | zero => exact ⟨0,o+1,s,by rw [List.cons_append,←e]; simp [spell,List.replicate_succ],by omega,p,ev⟩
      | succ z =>
        refine ⟨0,1,(z+1)::o::s,by rw [List.cons_append,←e]; simp [spell],by omega,?_,by simp; omega⟩
        intro a m
        rcases List.mem_cons.mp m with rfl|m
        · omega
        rcases List.mem_cons.mp m with rfl|m
        · exact o0
        · exact p a m
theorem bump_pos : ∀ (V : Z) (k : Nat), Opus03.Order.Pos V → Opus03.Order.Pos (bump V k)
  | [], _, h => h
  | [a], k, h => by
    intro x m; have := h a (by simp); simp [bump] at m; omega
  | a::b::s, k, h => by
    intro x m
    rw [bump] at m
    · rcases List.mem_cons.mp m with rfl|m
      · exact h x (by simp)
      · exact bump_pos (b::s) k (fun y q => h y (List.mem_cons_of_mem _ q)) x m
    · simp
theorem bump_len : ∀ (V : Z) (k : Nat), (bump V k).length = V.length
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::s, k => by
    rw [bump]
    · rw [List.length_cons,bump_len (b::s) k]; rfl
    · simp

/-- every word that is not constant is a rotation of a run list -/
theorem runs_of_word (hn : 0<n) (x : Word n) (t : ∃ i, x i=true) (f : ∃ i, x i=false) :
    ∃ X, Valid n X ∧ rep hn (zw n X) = rep hn x := by
  have el : ∀ b, (∃ i, x i=b) → b∈List.ofFn x := by rintro b ⟨i,e⟩; exact List.mem_ofFn.mpr ⟨i,e⟩
  have len : (List.ofFn x).length=n := List.length_ofFn
  have back : ∀ l, l=List.ofFn x → RunWords.toWord n l=x := by
    intro l e; subst e; funext i; simp [RunWords.toWord]
  obtain ⟨a,k,e⟩ := split_true _ (el _ t)
  obtain ⟨z,o,s,e1,o0,p,ev⟩ := runs_list (List.replicate k false++a)
  have rot1 : rep hn (RunWords.toWord n (List.replicate k false++(a++[true])))=rep hn x := by
    have e' : (a++[true])++List.replicate k false=List.ofFn x := by rw [e]; simp
    rw [RunWords.rot_swap hn (a++[true]) (List.replicate k false) (by rw [e',len]),rep_rot,back _ e']
  rw [←List.append_assoc,←e1] at rot1
  have lsum : (z::o::s).sum=n := by
    rw [←spell_length,e1]
    have := congrArg List.length e; simp [len] at this ⊢; omega
  by_cases z0 : z=0
  · subst z0
    have sne : s≠[] := by
      rintro rfl
      have : false∈spell [0,o] := by
        rw [e1]
        have := el _ f; rw [e] at this
        rcases List.mem_append.mp this with q|q
        · simp [q]
        rcases List.mem_cons.mp q with q|q
        · cases q
        · simp only [List.mem_append]; exact .inl (.inl q)
      simp [spell] at this
    have sb := spell_bump s o ev sne
    refine ⟨bump s o,⟨bump_pos s o p,?_,by rw [bump_len]; exact ev,?_⟩,?_⟩
    · intro q; have := bump_len s o; rw [q] at this; exact sne (List.length_eq_zero_iff.mp this.symm)
    · rw [←spell_length,sb]; simp only [List.length_append,List.length_replicate,spell_length]
      simp at lsum; omega
    · rw [←rot1,zw,sb]
      have sp : spell (0::o::s)=List.replicate o true++spell s := by simp [spell]
      rw [sp,RunWords.rot_swap hn (List.replicate o true) (spell s) (by rw [←sp,spell_length,lsum]),rep_rot]
  · refine ⟨z::o::s,⟨?_,by simp,by simp; omega,lsum⟩,rot1⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    rcases List.mem_cons.mp m with rfl|m
    · exact o0
    · exact p y m

theorem exists_true {x : Word n} (h : 0<weight x) : ∃ i, x i=true := by
  apply Classical.byContradiction; intro q
  have : weight x=0 := by
    unfold weight; rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro i _ e; exact q ⟨i,e⟩
  omega
theorem exists_false {x : Word n} (h : weight x<n) : ∃ i, x i=false := by
  apply Classical.byContradiction; intro q
  have : weight x=n := by
    unfold weight
    rw [List.filter_eq_self.mpr]
    · simp
    · intro i _; cases c : x i; exact absurd ⟨i,c⟩ q; rfl
  omega

theorem odds_len : ∀ X : Z, Opus03.Order.Pos X → X.length%2=0 → X.length ≤ 2*odds X ∧ odds X + X.length/2 ≤ X.sum
  | [], _, _ => by simp [odds]
  | [_], _, h => by simp at h
  | z::o::s, p, h => by
    have := odds_len s (fun y m => p y (by simp [m])) (by simp at h; omega)
    have a := p z (by simp); have b := p o (by simp)
    simp [odds] at this ⊢; omega

/-- the words of weight 2 -/
theorem light2 (hn : 0<n) (n5 : 17≤n) (odd : n%2=1) {x : Word n} (w : weight x=2) :
    rep hn x=rep hn (zw n [n-2,2]) ∨ ∃ c, 1≤c ∧ 2*c+3≤n ∧ rep hn x=rep hn (zw n [n-2-c,1,c,1]) := by
  obtain ⟨X,v,e⟩ := runs_of_word hn x (exists_true (by omega)) (exists_false (by omega))
  have wX : odds X=2 := by rw [←weight_zw v.sum,BandFlow.wt_eq e,w]
  have s := v.sum; have ev := v.even
  have pX := v.pos
  have := (odds_len X pX ev).1
  match X, wX, s, ev, pX, this, v, e with
  | [z,o], wX, s, _, _, _, _, e =>
    simp [odds] at wX s
    exact .inl (by rw [←e]; congr 2; simp; omega)
  | [z,o,z',o'], wX, s, _, p, _, v, e =>
    have p1 := p z (by simp); have p2 := p o (by simp); have p3 := p z' (by simp); have p4 := p o' (by simp)
    simp [odds] at wX s
    right
    by_cases q : 2*z'+3≤n
    · exact ⟨z',p3,q,by rw [←e]; congr 2; simp; omega⟩
    · refine ⟨z,p1,by omega,?_⟩
      obtain ⟨i,r⟩ := zw_rt hn v.sum v.even 1
      rw [←e,←rep_rot i,←r]; congr 2; simp [rt]; omega
  | [], wX, _, _, _, _, _, _ => simp [odds] at wX
  | [_], _, _, h, _, _, _, _ => simp at h
  | [_,_,_], _, _, h, _, _, _, _ => simp at h
  | _::_::_::_::_::_, _, _, _, _, h, _, _ => simp at h; omega

/-- the words of weight n-2 -/
theorem heavy2 (hn : 0<n) (n5 : 17≤n) (odd : n%2=1) {x : Word n} (w : weight x=n-2) :
    rep hn x=rep hn (zw n [2,n-2]) ∨ ∃ h, 1≤h ∧ 2*h+3≤n ∧ rep hn x=rep hn (zw n [1,2*h,1,n-2-2*h]) := by
  obtain ⟨X,v,e⟩ := runs_of_word hn x (exists_true (by omega)) (exists_false (by omega))
  have wX : odds X=n-2 := by rw [←weight_zw v.sum,BandFlow.wt_eq e,w]
  have s := v.sum; have ev := v.even
  have pX := v.pos
  have := (odds_len X pX ev).2
  match X, wX, s, ev, pX, this, v, e with
  | [z,o], wX, s, _, _, _, _, e =>
    simp [odds] at wX s
    exact .inl (by rw [←e]; congr 2; simp; omega)
  | [z,o,z',o'], wX, s, _, p, _, v, e =>
    have p1 := p z (by simp); have p2 := p o (by simp); have p3 := p z' (by simp); have p4 := p o' (by simp)
    simp [odds] at wX s
    right
    by_cases q : o%2=0
    · exact ⟨o/2,by omega,by omega,by rw [←e]; congr 2; simp; omega⟩
    · refine ⟨o'/2,by omega,by omega,?_⟩
      obtain ⟨i,r⟩ := zw_rt hn v.sum v.even 1
      rw [←e,←rep_rot i,←r]; congr 2; simp [rt]; omega
  | [], wX, _, _, _, _, _, _ => simp [odds] at wX; omega
  | [_], _, _, h, _, _, _, _ => simp at h
  | [_,_,_], _, _, h, _, _, _, _ => simp at h
  | _::_::_::_::_::_, wX, s, ev, _, h, _, _ => rw [wX,s] at h; simp only [List.length_cons] at h ev; omega

/-- two listed words of one orbit are equal -/
theorem listed_eq (S : (P.map (rep hn)).Nodup) {u v : Word n} (a : u∈P) (b : v∈P) (e : rep hn u=rep hn v) : u=v := by
  obtain ⟨i,A⟩ := List.mem_iff_getElem.mp a
  obtain ⟨j,B⟩ := List.mem_iff_getElem.mp b
  have : i=j := Opus02.repPos S (A : DD.Blocks.At P i u) (B : DD.Blocks.At P j v) e
  subst this
  exact DD.Blocks.At.uniq (l:=P) A B
end Board4

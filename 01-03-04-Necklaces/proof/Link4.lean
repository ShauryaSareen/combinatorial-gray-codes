import Dir4
/-! **One component.** Every band word of `P` is joined to `σ` by edges of the board. A word is first joined to
an earlier word (`descend`); the only words for which this fails are `σ`, `x⁺₁` and, when `3 ∣ n`, the word `u0`
whose addition comes from CBA. The piece of `u0` ends with ABA (gap lemma), and ABA is entered from a word that is
earlier than `u0`. -/
open DD Flux
open DD.Blocks (tag Safe At)
open Opus03 (Valid strm tagL better)
open Attach (Via)
namespace Board4
variable {n mm : Nat} {hn : 0<n} {Q P : List (Word n)} {k : Nat×Nat} {p x y X Y : Z}

/-! ### Edges of the board -/
theorem ori_even {u v : Word n} (h : weight u%2=0) : ori (u,v)=(u,v) := by simp [ori,h]
theorem ori_odd {u v : Word n} (h : weight u%2=1) : ori (u,v)=(v,u) := by simp [ori,h]

theorem via_edge {u v : Word n} (nr : Near P u v) (e : band 3 u ∧ weight u%2=0) (o' : band 3 v ∧ weight v%2=1)
    (nc : (u,v)∉cutArcs n) : Via (boardT n P) u v := by
  apply Via.step
  unfold boardT
  have pp : Proper P (u,v) := ⟨⟨nr.left,e⟩,⟨nr.right,o'⟩⟩
  have m := mem_edges (e:=(u,v)) nr pp
  by_cases s : (u,v)∈straightArcs n
  · refine List.mem_append_left _ ?_
    unfold straightArcs up at s
    obtain ⟨z,mz,e⟩ := List.mem_map.mp s
    obtain ⟨w,mw,hz⟩ := List.mem_flatMap.mp mz
    refine List.mem_map.mpr ⟨z,List.mem_flatMap.mpr ⟨w,mw,?_⟩,e⟩
    simp only [Sw.straight,Sw.all,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · refine List.mem_append_right _ (List.mem_append_left _ ?_)
    exact List.mem_filter.mpr ⟨m,by simpa using ⟨nc,s⟩⟩
theorem via_near (F : Facts hn P) {u v : Word n} (nr : Near P u v) (bu : band 3 u) (bv : band 3 v)
    (nc : (u,v)∉cutArcs n) (nc' : (v,u)∉cutArcs n) : Via (boardT n P) u v := by
  have := adj_weight (near_adj F.walk nr)
  by_cases h : weight u%2=0
  · exact via_edge nr ⟨bu,h⟩ ⟨bv,by omega⟩ nc
  · exact (via_edge nr.symm ⟨bv,by omega⟩ ⟨bu,by omega⟩ nc').rev
theorem via_add {e : Z×Z} (h : e∈allAdds n) : Via (boardT n P) (zw n e.1) (zw n e.2) := by
  apply Via.step
  unfold boardT addArcs up
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,h,rfl⟩))
theorem via_sw {s : Sw Z} (h : s∈switches n) : Via (boardT n P) (zw n s.a) (zw n s.b) ∧ Via (boardT n P) (zw n s.c) (zw n s.d) ∧
    Via (boardT n P) (zw n s.a) (zw n s.d) ∧ Via (boardT n P) (zw n s.c) (zw n s.b) := by
  have go : ∀ {a b : Z}, (a,b)∈s.all → Via (boardT n P) (zw n a) (zw n b) := by
    intro a b m
    apply Via.step
    unfold boardT choiceArcs up
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(a,b),List.mem_flatMap.mpr ⟨s,h,m⟩,rfl⟩)
  exact ⟨go (by simp [Sw.all]),go (by simp [Sw.all]),go (by simp [Sw.all]),go (by simp [Sw.all])⟩
theorem sw_mem (o : n=2*mm+1) : sig n∈switches n ∧ msw n∈switches n ∧ (∀ c, 2≤c → c+1≤mm → lam n c∈switches n) ∧
    (∀ x, n=3*(x+1) → rsw x∈switches n) := by
  have hm : m n = mm := by unfold m; omega
  unfold switches; rw [hm]
  refine ⟨by simp,by simp,?_,?_⟩
  · intro c a b
    simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
    exact .inr (.inr (.inr ⟨c-2,by omega,by congr 1; omega⟩))
  · intro x e
    rw [if_pos (by omega),show n/3-1=x by omega]; simp

/-! ### Positions from order -/
theorem loop_strict : ∀ (X Y : Z) (k i o : Nat) (p : Prop), Opus03.loop p k i o X Y → k=min X.length Y.length →
    Opus03.loop False k i o X Y ∨ X.take k=Y.take k
  | [], Y, k, i, o, p, h, e => by simp at e; subst e; right; simp
  | _::_, [], k, i, o, p, h, e => by simp at e; subst e; right; simp
  | a::X, b::Y, k, i, o, p, h, e => by
    cases k with
    | zero => right; simp
    | succ k =>
      rw [Opus03.loop] at h ⊢
      rcases h with h|⟨h,q⟩
      · exact .inl (.inl h)
      · rcases loop_strict X Y k _ _ p q (by simp at e ⊢; omega) with r|r
        · exact .inl (.inr ⟨h,r⟩)
        · right; simp [h,r]
theorem better_strict (h : better false 0 X Y) (ne : X≠Y) : better true 0 X Y := by
  unfold better at h ⊢
  by_cases le : X.length=Y.length
  · rcases loop_strict X Y _ _ _ _ h (by simp) with r|r
    · simpa using r
    · rw [le] at r; simp at r
      have a := List.take_of_length_le (l:=X) (i:=Y.length) (by omega)
      rw [a] at r; exact absurd r ne
  · have : (false=false ∧ X.length=Y.length) = (true=false ∧ X.length=Y.length) := by simp [le]
    rwa [this] at h

theorem after (pr : Prot hn Q P) (hX : Saf hn X) (hY : Saf hn Y) {i j : Nat}
    (A : At P i (zw n X)) (B : At P j (zw n Y)) (l : i≤j) : better false 0 X Y := by
  rw [Opus03.better_iff hn hX.1 hY.1]
  intro q
  have A' := A; have B' := B
  rw [zw_tag hn hX.1] at A'
  rw [zw_tag hn hY.1] at B'
  have := hY.kept.before hX.kept pr q B' A'
  omega
theorem after' (pr : Prot hn Q P) (hX : Saf hn X) (hY : Saf hn Y) {i j : Nat}
    (A : At P i (zw n X)) (B : At P j (zw n Y)) (l : i<j) : better true 0 X Y := by
  refine better_strict (after pr hX hY A B (by omega)) ?_
  rintro rfl
  have := A.posEq B (nodupP pr); omega

theorem at_of {u : Word n} (h : u∈P) : ∃ i, At P i u := List.mem_iff_getElem.mp h
theorem link_at (nd : P.Nodup) {u v : Word n} (l : DD.Link u v P) {j : Nat} (B : At P j v) : ∃ i, i+1=j ∧ At P i u := by
  obtain ⟨i,a,b⟩ := DD.Blocks.positions l
  exact ⟨i,b.posEq B nd,a⟩

/-! ### Runs with their additions -/
theorem W.Run.full (n17 : 17≤n) : ∀ {s t u : Z} {l : List (Z×Z)}, W.Run hn k s l u → (Saf hn s ∨ s.length=12) →
    ∀ e∈l, ∃ p, W.Step hn k p e ∧ (e.1,p)∈Board4.adds s t l ∧ (Saf hn p ∨ p.length=12)
  | _, _, _, [], _, _, e, h => by simp at h
  | s, t, _, a::l, r, hs, e, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨s,r.1,by simp [Board4.adds],hs⟩
    · have h2 : Saf hn a.2 ∨ a.2.length=12 := by
        rcases r.1 with c|⟨h,_,c,_⟩
        · exact .inl c.st.hi
        · exact .inr (by rw [c.eq]; rfl)
      obtain ⟨p,a1,a2,a3⟩ := W.Run.full n17 (t:=t) r.2 h2 e h
      exact ⟨p,a1,by simp [Board4.adds,a2],a3⟩
/-- last addition; without an exceptional step the last word is safe -/
theorem W.Run.final (noex : ∀ p e, W.Step hn k p e → W.CSt hn k p e) : ∀ {s t u : Z} {l : List (Z×Z)},
    W.Run hn k s l u → Saf hn s → (t,u)∈Board4.adds s t l ∧ Saf hn u
  | _, _, _, [], r, hs => by cases r; exact ⟨by simp [Board4.adds],hs⟩
  | s, t, _, a::l, r, hs => by
    obtain ⟨b,c⟩ := W.Run.final noex (t:=t) r.2 (noex _ _ r.1).st.hi
    exact ⟨by simp [Board4.adds,b],c⟩
theorem adds_mem (o : n=2*mm+1) (hk : k∈ids mm) {e : Z×Z} (h : e∈(cid n k).adds) : e∈allAdds n := by
  unfold allAdds
  rw [chains_ids o]
  exact List.mem_flatMap.mpr ⟨cid n k,List.mem_map.mpr ⟨k,hk,rfl⟩,h⟩
theorem src_saf (n17 : 17≤n) (o : n=2*mm+1) (hk : k∈ids mm) : Saf hn (cid n k).src := by
  rcases mem_ids.mp hk with rfl|rfl|⟨c,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · exact w_sigma n mm hn n17 o
  · exact w_sigma n mm hn n17 o
  · exact (w_xm n mm c hn n17 o a (by omega)).cast (by show _=xm n c; zeq)
  · exact saf_xp n17 o a b

/-- every cut start has its addition on the board -/
theorem cut_entry (n17 : 17≤n) (o : n=2*mm+1) {e : Z×Z} (h : e∈allCuts n) :
    ∃ k p, W.Step hn k p e ∧ (e.1,p)∈allAdds n ∧ (Saf hn p ∨ p.length=12) := by
  obtain ⟨c,mc,me⟩ := List.mem_flatMap.mp h
  rw [chains_ids o] at mc
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mc
  obtain ⟨u,r,_⟩ := good_id (hn:=hn) n17 o mk
  obtain ⟨p,a,b,c⟩ := W.Run.full n17 (t:=(cid n k).sink) r (.inl (src_saf n17 o mk)) e me
  exact ⟨k,p,a,adds_mem o mk b,c⟩
/-- every ordinary sink has a forward addition on the board -/
theorem sink_entry (n17 : 17≤n) (o : n=2*mm+1) (hk : k∈ids mm) (ne : ∀ h, k=(1,2*h) → n≠6*h+3) :
    ∃ u, ((cid n k).sink,u)∈allAdds n ∧ Saf hn u ∧ better true 0 u (cid n k).sink := by
  obtain ⟨u,r,_,_,f⟩ := good_id (hn:=hn) n17 o hk
  obtain ⟨a,b⟩ := W.Run.final (t:=(cid n k).sink) (fun p e s => by
    rcases s with s|⟨h,e1,s,_⟩
    · exact s
    · exact absurd s.len (ne h e1)) r (src_saf n17 o hk)
  refine ⟨u,adds_mem o hk a,b,?_⟩
  rcases f with f|⟨h,_,e1,e2,_⟩
  · exact f
  · exact absurd e1 (ne h e2)

/-! ### Which pairs are not cuts -/
theorem not_cut_light (n17 : 17≤n) (o : n=2*mm+1) (hX : Valid n X) (l : odds X≤3) :
    (zw n X,zw n Y)∉cutArcs n ∧ (zw n Y,zw n X)∉cutArcs n := by
  have hn : 0<n := by omega
  have key : ∀ {e : Z×Z}, e∈allCuts n → 4≤odds e.1 ∧ 4≤odds e.2 := by
    intro e me
    obtain ⟨k,_,p,st⟩ := cut_step (hn:=hn) n17 o me
    rcases st with st|⟨h,_,st,_⟩
    · have a := st.st.floor; have b := st.st.even; have c := st.st.up; omega
    · have a := st.big; rw [st.eq]; simp [wABA,wCBA,odds]; omega
  constructor <;> intro m <;> obtain ⟨e,me,q⟩ := List.mem_map.mp m <;> obtain ⟨q1,q2⟩ := Prod.mk.inj q <;>
    obtain ⟨k,_,p,st⟩ := cut_step (hn:=hn) n17 o me <;> have v := W.Step.facts (x:=e.1) (y:=e.2) st n17
  · have := (key me).1; rw [zw_inj hn v.1 hX q1] at this; omega
  · have := (key me).2; rw [zw_inj hn v.2.1 hX q2] at this; omega
end Board4

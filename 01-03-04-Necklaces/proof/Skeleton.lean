import Telescope
/-! The balance theorem for the board, from pointwise facts about one list `P`.
`Dispatch.Valid`, `Twice` and the degrees are conclusions here, not premises. -/
open DD Flux
namespace Board4
open Classical
variable {n : Nat} {hn : 0<n} {P : List (Word n)}

/-- an arc whose ends are band entries of `P`, first end even, second end odd -/
def Proper (P : List (Word n)) (e : Arc (Word n)) : Prop :=
  (e.1 ∈ P ∧ band 3 e.1 ∧ weight e.1 % 2 = 0) ∧ (e.2 ∈ P ∧ band 3 e.2 ∧ weight e.2 % 2 = 1)

noncomputable def crossing (P : List (Word n)) : List (Word n × Word n) :=
  (pairs P).filter fun e => decide ((band 3 e.1 ∧ ¬band 3 e.2) ∨ (¬band 3 e.1 ∧ band 3 e.2))

structure Facts (hn : 0<n) (P : List (Word n)) : Prop where
  span : Spans hn 0 P
  walk : Walk (OrbAdj hn) P
  /-- the two ends of `P` are outside the band -/
  first : ∀ v l, P = v::l → ¬band 3 v
  last : ∀ v l, P = l++[v] → ¬band 3 v
  /-- the deleted edges have exactly the incidences of the chain ends -/
  deficit : ∀ v, band 3 v → inc v (crossing P) =
    (((chains n).map fun c => zw n c.src) ++ ((chains n).map fun c => zw n c.sink)).count v
  cutIn : ∀ e ∈ cutArcs n, Near P e.1 e.2 ∧ Proper P e
  straightIn : ∀ e ∈ straightArcs n, Near P e.1 e.2 ∧ Proper P e
  distinct : (cutArcs n ++ straightArcs n).Nodup
  addOk : ∀ e ∈ addArcs n, OrbAdj hn e.1 e.2 ∧ Proper P e
  altOk : ∀ s ∈ switches n, OrbAdj hn (zw n s.a) (zw n s.d) ∧ OrbAdj hn (zw n s.c) (zw n s.b)

theorem ori_turn (e : Word n × Word n) : ori e = e ∨ ori e = (e.2,e.1) := by
  unfold ori; split <;> simp

theorem near_adj (w : Walk (OrbAdj hn) P) {u v : Word n} (h : Near P u v) : OrbAdj hn u v := by
  rcases h with ⟨a,b,e⟩|⟨a,b,e⟩
  · exact w u v a b e
  · exact OrbAdj.symm _ _ (w v u a b e)

theorem mem_edges {e : Word n × Word n} (h : Near P e.1 e.2) (p : Proper P e) : e ∈ bandEdges 3 P := by
  obtain ⟨a,b⟩ := e
  have ha : weight a % 2 = 0 := p.1.2.2
  have hb : weight b % 2 = 1 := p.2.2.2
  unfold bandEdges
  rw [List.mem_map]
  rcases h with h|h
  · exact ⟨(a,b),List.mem_filter.mpr ⟨mem_pairs.mpr h,by simpa using ⟨p.1.2.1,p.2.2.1⟩⟩,by simp [ori,ha]⟩
  · exact ⟨(b,a),List.mem_filter.mpr ⟨mem_pairs.mpr h,by simpa using ⟨p.2.2.1,p.1.2.1⟩⟩,by simp [ori,hb]⟩

/-- one flip changes the weight by one -/
theorem adj_weight {u v : Word n} (h : OrbAdj hn u v) : weight u = weight v + 1 ∨ weight v = weight u + 1 := by
  have : 0 < (BandFlow.hits hn u v).length := BandFlow.hitEdge.mpr h
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos this
  have e := BandFlow.wt_eq (BandFlow.memHits.mp mi)
  have c := BandFlow.changeWeight u i
  cases b : u i
  · have := c.2 b; omega
  · have := c.1 b; omega

theorem edges_proper (w : Walk (OrbAdj hn) P) {e : Word n × Word n} (h : e ∈ bandEdges 3 P) :
    Near P e.1 e.2 ∧ Proper P e := by
  unfold bandEdges at h
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨m,k⟩ := List.mem_filter.mp m
  have k : band 3 a ∧ band 3 b := by simpa using k
  have l := mem_pairs.mp m
  have q := adj_weight (near_adj w (.inl l))
  have na : Near P a b := .inl l
  unfold ori
  simp only
  split
  · exact ⟨na,⟨na.left,k.1,by assumption⟩,⟨na.right,k.2,by simp only; omega⟩⟩
  · exact ⟨na.symm,⟨na.right,k.2,by simp only; omega⟩,⟨na.left,k.1,by simp only; omega⟩⟩

theorem mem_A {v : Word n} : v ∈ boardA n P ↔ v∈P ∧ band 3 v ∧ weight v % 2 = 0 := by
  simp [boardA]
theorem mem_B {v : Word n} : v ∈ boardB n P ↔ v∈P ∧ band 3 v ∧ weight v % 2 = 1 := by
  simp [boardB]

theorem filterSplit {α : Type} (p q r : α → Bool) (l : List α)
    (h : ∀ x∈l, p x = (q x || r x) ∧ (q x && r x) = false) : (l.filter q ++ l.filter r).Perm (l.filter p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    have := h a (by simp)
    cases hq : q a <;> cases hr : r a <;> simp [hq,hr] at this <;> simp [hq,hr,this]
    · exact ih
    · exact List.perm_middle.trans (ih.cons _)
    · exact ih

theorem parts : (boardA n P ++ boardB n P).Perm (P.filter fun w => decide (band 3 w)) := by
  apply filterSplit
  intro x _
  have : weight x % 2 = 0 ∨ weight x % 2 = 1 := by omega
  rcases this with h|h <;> by_cases b : band 3 x <;> simp [h,b]

theorem spanBand (n6 : 6 ≤ n) (s : Spans hn 0 P) : Spans hn 3 (boardA n P ++ boardB n P) := by
  have p := (parts (P:=P)).map (rep hn)
  refine ⟨p.nodup_iff.mpr ?_,?_,?_⟩
  · exact ((List.filter_sublist (l:=P)).map (rep hn)).nodup s.1
  · intro a m
    rcases List.mem_append.mp m with m|m
    · exact (mem_A.mp m).2.1
    · exact (mem_B.mp m).2.1
  · intro a b
    have hle : weight a ≤ n := by unfold weight; simpa using List.length_filter_le a (List.finRange n)
    obtain ⟨v,m,e⟩ := List.mem_map.mp (s.2.2 a ⟨Nat.zero_le _,by omega⟩)
    apply p.symm.subset
    refine List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨m,?_⟩,e⟩
    have := BandFlow.wt_eq e
    simpa [band,this] using b

/-- path degree inside the band plus deleted incidences is two -/
theorem edges_plus (F : Facts hn P) (v : Word n) (b : band 3 v) (m : v∈P) :
    inc v (bandEdges 3 P) + inc v (crossing P) = 2 := by
  have nd := DD.nodup_map F.span.1
  have total : inc v (pairs P) = 2 := by
    have c : P.count v = 1 := by rw [nd.count,if_pos m]
    cases h : P with
    | nil => rw [h] at m; simp at m
    | cons a l =>
      have q := inc_pairs v a l
      have h1 : one v a = 0 := by
        unfold one; rw [if_neg]; rintro rfl; exact F.first _ l h b
      have h2 : one v ((a::l).getLast (by simp)) = 0 := by
        unfold one; rw [if_neg]; intro e
        apply F.last v (a::l).dropLast ?_ b
        rw [h,←e,List.dropLast_concat_getLast]
      rw [h] at c
      omega
  unfold bandEdges
  rw [inc_turn v ori ori_turn]
  rw [inc_filter v (fun e => decide (band 3 e.1 ∧ band 3 e.2))] at total
  rw [←total]; congr 1
  rw [inc_filter v (fun e => decide ((band 3 e.1 ∧ ¬band 3 e.2) ∨ (¬band 3 e.1 ∧ band 3 e.2)))
    ((pairs P).filter _)]
  refine Eq.trans ?_ (congrArg (_ + ·) (inc_zero ?_).symm)
  · rw [Nat.add_zero]; unfold crossing; congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h1 : band 3 e.1 <;> by_cases h2 : band 3 e.2 <;> simp [h1,h2]
  · intro e he
    simp only [List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at he
    constructor <;> rintro rfl
    · by_cases h2 : band 3 e.2
      · exact he.1.2 ⟨b,h2⟩
      · exact he.2 (.inl ⟨b,h2⟩)
    · by_cases h1 : band 3 e.1
      · exact he.1.2 ⟨h1,b⟩
      · exact he.2 (.inr ⟨h1,b⟩)

/-- cuts and straight edges are separate occurrences inside the path edges -/
theorem edges_split (F : Facts hn P) :
    (bandEdges 3 P).Perm (cutArcs n ++ (straightArcs n ++ kept n P)) := by
  have nd : (bandEdges 3 P).Nodup := nodup_turn (DD.nodup_map F.span.1) ori _ ori_turn
  rw [←List.append_assoc]
  refine perm_of_mem nd ?_ ?_
  rotate_left
  · intro e
    simp only [kept,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · intro h
      by_cases h1 : e∈cutArcs n
      · exact .inl (.inl h1)
      by_cases h2 : e∈straightArcs n
      · exact .inl (.inr h2)
      exact .inr ⟨h,h1,h2⟩
    · rintro ((h|h)|h)
      · exact mem_edges (F.cutIn e h).1 (F.cutIn e h).2
      · exact mem_edges (F.straightIn e h).1 (F.straightIn e h).2
      · exact h.1
  · refine List.nodup_append.mpr ⟨F.distinct,nd.filter _,?_⟩
    rintro a ha b hb rfl
    have := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at this
    rcases List.mem_append.mp ha with h|h
    · exact this.1 h
    · exact this.2 h

/-- **Every band entry of `P` has degree exactly two in `boardR`.** -/
theorem degree_two (F : Facts hn P) (v : Word n) (b : band 3 v) (m : v∈P) : inc v (boardR n P) = 2 := by
  have h1 := edges_plus F v b m
  rw [inc_perm v (edges_split F),inc_append,inc_append,F.deficit v b] at h1
  have h2 := telescopes (zw n) v (chains n)
  change inc v (addArcs n) = inc v (cutArcs n) + _ at h2
  unfold boardR
  rw [inc_append,inc_append]; omega

theorem R_proper (F : Facts hn P) {e} (h : e ∈ boardR n P) : Proper P e := by
  unfold boardR at h
  rcases List.mem_append.mp h with h|h
  · exact (F.straightIn e h).2
  rcases List.mem_append.mp h with h|h
  · exact (edges_proper F.walk (List.mem_filter.mp h).1).2
  · exact (F.addOk e h).2

theorem twice (F : Facts hn P) : Twice (boardA n P) (boardB n P) (boardR n P) := by
  have nd := DD.nodup_map F.span.1
  constructor <;> rw [List.perm_iff_count] <;> intro v <;> rw [List.count_append]
  · by_cases h : v ∈ boardA n P
    · rw [List.Nodup.count (show (boardA n P).Nodup from nd.filter _),if_pos h]
      obtain ⟨h1,h2,h3⟩ := mem_A.mp h
      have d := degree_two F v h2 h1
      have z : ((boardR n P).map Prod.snd).count v = 0 := by
        rw [List.count_eq_zero]; intro q
        obtain ⟨e,me,rfl⟩ := List.mem_map.mp q
        have := (R_proper F me).2.2.2; omega
      unfold inc at d; omega
    · rw [List.count_eq_zero.mpr h,List.count_eq_zero.mpr]
      intro q
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp q
      exact h (mem_A.mpr (R_proper F me).1)
  · by_cases h : v ∈ boardB n P
    · rw [List.Nodup.count (show (boardB n P).Nodup from nd.filter _),if_pos h]
      obtain ⟨h1,h2,h3⟩ := mem_B.mp h
      have d := degree_two F v h2 h1
      have z : ((boardR n P).map Prod.fst).count v = 0 := by
        rw [List.count_eq_zero]; intro q
        obtain ⟨e,me,rfl⟩ := List.mem_map.mp q
        have := (R_proper F me).1.2.2; omega
      unfold inc at d; omega
    · rw [List.count_eq_zero.mpr h,List.count_eq_zero.mpr]
      intro q
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp q
      exact h (mem_B.mpr (R_proper F me).2)

/-- the complete switch board, one occurrence per switch -/
theorem boardOk (S : List (Sw Z)) (K : Arcs n) :
    Board (up n (S.flatMap Sw.straight) ++ K) (up n (S.flatMap Sw.all) ++ K) := by
  induction S with
  | nil => exact .fixed
  | cons s S ih =>
    simp only [List.flatMap_cons,up,Sw.straight,Sw.all,List.map_cons,List.cons_append,List.nil_append] at ih ⊢
    exact .add ih

theorem legal (F : Facts hn P) : ∀ e ∈ boardT n P, OrbAdj hn e.1 e.2 := by
  intro e h
  unfold boardT at h
  rcases List.mem_append.mp h with h|h
  · unfold choiceArcs up at h
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,ms,mz⟩ := List.mem_flatMap.mp mz
    have st : ∀ y ∈ s.straight, OrbAdj hn (zw n y.1) (zw n y.2) := fun y my =>
      near_adj F.walk (F.straightIn (zw n y.1,zw n y.2)
        (List.mem_map.mpr ⟨y,List.mem_flatMap.mpr ⟨s,ms,my⟩,rfl⟩)).1
    simp only [Sw.all,List.mem_cons,List.not_mem_nil,or_false] at mz
    rcases mz with rfl|rfl|rfl|rfl
    · exact st _ (by simp [Sw.straight])
    · exact st _ (by simp [Sw.straight])
    · exact (F.altOk s ms).1
    · exact (F.altOk s ms).2
  rcases List.mem_append.mp h with h|h
  · exact near_adj F.walk (edges_proper F.walk (List.mem_filter.mp h).1).1
  · exact (F.addOk e h).1

theorem size3 (F : Facts hn P) (n6 : 6 ≤ n) : 3 ≤ (boardA n P ++ boardB n P).length := by
  -- the two straight edges of Σ have four proper ends; distinct arcs give at least three of them
  have hs : ∀ e ∈ up n (sig n).straight, e ∈ straightArcs n := by
    intro e h
    unfold straightArcs up at *
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨y,List.mem_flatMap.mpr ⟨sig n,by simp [switches],my⟩,rfl⟩
  have nd := (List.nodup_append.mp F.distinct).2.1
  have p1 := (F.straightIn _ (hs (zw n (sig n).a,zw n (sig n).b) (by simp [up,Sw.straight]))).2
  have p2 := (F.straightIn _ (hs (zw n (sig n).c,zw n (sig n).d) (by simp [up,Sw.straight]))).2
  have ne : (zw n (sig n).a,zw n (sig n).b) ≠ (zw n (sig n).c,zw n (sig n).d) := by
    have : straightArcs n = (zw n (sig n).a,zw n (sig n).b) :: (zw n (sig n).c,zw n (sig n).d) ::
        up n (((switches n).drop 1).flatMap Sw.straight) := by
      simp [straightArcs,switches,up,Sw.straight]
    rw [this] at nd
    intro e; exact (List.nodup_cons.mp nd).1 (by rw [e]; simp)
  have sp := (spanBand (hn:=hn) n6 F.span).1
  have nds := DD.nodup_map sp
  apply Classical.byContradiction; intro bad
  have key : ∃ l : List (Word n), l.Nodup ∧ l ⊆ boardA n P ++ boardB n P ∧ l.length = 3 := by
    have a1 := List.mem_append_left (boardB n P) (mem_A.mpr p1.1)
    have a2 := List.mem_append_left (boardB n P) (mem_A.mpr p2.1)
    have b1 := List.mem_append_right (boardA n P) (mem_B.mpr p1.2)
    have b2 := List.mem_append_right (boardA n P) (mem_B.mpr p2.2)
    have w1 := p1.1.2.2; have w2 := p2.1.2.2; have w3 := p1.2.2.2; have w4 := p2.2.2.2
    simp only at a1 a2 b1 b2 w1 w2 w3 w4
    have x (u v : Word n) (h : weight u % 2 = 0) (g : weight v % 2 = 1) : u ≠ v := by
      rintro rfl; omega
    by_cases q : zw n (sig n).a = zw n (sig n).c
    · have r : zw n (sig n).b ≠ zw n (sig n).d := fun r => ne (by rw [q,r])
      refine ⟨[_,_,_],?_,List.cons_subset.mpr ⟨a1,List.cons_subset.mpr ⟨b1,List.cons_subset.mpr ⟨b2,List.nil_subset _⟩⟩⟩,rfl⟩
      simp [x _ _ w1 w3,x _ _ w1 w4,r]
    · refine ⟨[_,_,_],?_,List.cons_subset.mpr ⟨a1,List.cons_subset.mpr ⟨a2,List.cons_subset.mpr ⟨b1,List.nil_subset _⟩⟩⟩,rfl⟩
      simp [x _ _ w1 w3,x _ _ w2 w3,q]
  obtain ⟨l,l1,l2,l3⟩ := key
  have := sizeBound l1 l2
  omega

/-- **`Dispatch.Valid` from the pointwise facts.** -/
theorem valid_of_facts (F : Facts hn P) (n6 : 6 ≤ n) : Dispatch.Valid (board n P hn) where
  span := spanBand n6 F.span
  size := size3 F n6
  choices := boardOk (switches n) _
  degree := twice F
  legal := legal F
end Board4

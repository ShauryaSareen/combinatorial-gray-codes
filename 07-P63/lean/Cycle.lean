import Direct
/-! The quotient cycle on boards, from layer laceability and `Frame.assemble`. -/
namespace P63.D
open Star P63.Q Frame
variable {k : Nat}

theorem seg_of_walk (t : Board k) : ∀ (l : List (Board k)) (a b : Board k), l.head? = some a →
    l.getLast? = some b → IsWalk l → Seg (Step t) (.ord a) (l.map .ord) (.ord b) 0
  | [], _, _, h, _, _ => by simp at h
  | [_], _, _, rfl, h, _ => by simp at h; subst h; exact .one _
  | c::d::l, _, b, rfl, h, w =>
    .c (flat w.1) (seg_of_walk t (d::l) d b rfl (by simpa [List.getLast?_cons_cons] using h) w.2) rfl

/-- Lists in a layer are lists of indices. -/
theorem pull (j : Fin k) : ∀ l : List (Board k), (∀ a ∈ l, a.atPos (some j) = none) →
    ∃ q : List (X k), q.map (dB j) = l
  | [], _ => ⟨[], rfl⟩
  | a::l, h => by
    obtain ⟨q, hq⟩ := pull j l fun b hb => h b (.tail _ hb)
    exact ⟨rd j a (h a (.head _)) :: q, by rw [List.map_cons, dB_rd, hq]⟩

/-- Layer paths, listed by index. -/
theorem layer (hk : 4 ≤ k) (j : Fin k) (a b : X k) (h : par b = !par a) :
    ∃ q : List (X k), q.head? = some a ∧ q.getLast? = some b ∧ q.Nodup ∧ (∀ u, u ∈ q) ∧
      IsWalk (q.map (dB j)) ∧ q.length = fact k := by
  obtain ⟨l,h1,h2,h3,h4,h5,h6⟩ := layer_laceability hk j (dB j a) (dB j b)
    (by rw [dB_at, dB_at]) (by have := par_flip.1 h; rw [parity_dB, parity_dB]
                               have := parity_lt a.1; have := parity_lt b.1; omega)
  obtain ⟨q, rfl⟩ := pull j l fun c hc => by rw [(h4 c).1 hc, dB_at]
  have opt : ∀ {o : Option (X k)} {x : X k}, o.map (dB j) = some (dB j x) → o = some x := by
    intro o x h
    cases o with
    | none => simp at h
    | some y => rw [Option.map_some] at h; exact congrArg some (dB_inj (Option.some.inj h))
  refine ⟨q, opt (by rw [← List.head?_map]; exact h1), opt (by rw [← List.getLast?_map]; exact h2),
    ?_, fun u => ?_, h5, by simpa using h6⟩
  · exact List.Pairwise.imp (fun h e => h (congrArg _ e)) (List.pairwise_map.1 h3)
  · obtain ⟨v, hv, e⟩ := List.mem_map.1 ((h4 (dB j u)).2 (by rw [dB_at, dB_at]))
    exact dB_inj e ▸ hv

theorem ch_of_walk (hk : 4 ≤ k) : ∀ q : List (X k), IsWalk (q.map (dB (lst hk))) → Ch (R hk) q
  | [], _ => trivial
  | [_], _ => trivial
  | _::_::_, h => ⟨h.1, ch_of_walk hk _ h.2⟩

/-- A Hamilton cycle of X through any vertex. -/
theorem ham (hk : 4 ≤ k) (x : X k) : ∃ l : List (X k), (x :: l).Nodup ∧ (∀ u, u ∈ x :: l) ∧
    Ch (R hk) (x :: l) ∧ (∀ b, (x :: l).getLast? = some b → R hk b x) ∧ (x::l).length = fact k := by
  have ne : lst hk ≠ fst hk := by simp [lst, fst, Fin.ext_iff]; omega
  let y : X k := rd (lst hk) (mul (dB (lst hk) x) (tau (fst hk)))
    (by simp [swap_other ne, dB_at])
  have hy : R hk x y := ⟨fst hk, edge_iff.2 (by rw [dB_rd])⟩
  obtain ⟨q,h1,h2,h3,h4,h5,h6⟩ := layer hk (lst hk) x y (R_flip hk _ _ hy)
  obtain ⟨l, rfl⟩ : ∃ l, q = x :: l := by cases q <;> simp_all
  refine ⟨l, h3, h4, ch_of_walk hk _ h5, ?_, h6⟩
  intro b hb
  rw [h2] at hb; cases hb
  exact hy.symm

/-! ## Listing every quotient vertex once -/
inductive Tag (k : Nat) | a | h | b | d (j : Fin k)
def E (t : Board k) : Tag k → X k → QV k
  | .a => vA | .h => vH | .b => vB t | .d j => vD j

def Good (hk : 4 ≤ k) : Tag k → Prop | .d j => j ≠ fst hk | _ => True

theorem E_inj (hk : 4 ≤ k) {t : Board k} (ht : Small t) {p q : Tag k} {u v : X k} (hp : Good hk p)
    (hq : Good hk q) (h : E t p u = E t q v) : p = q ∧ u = v := by
  have sl : ∀ {c d : Board k} {r s : Slot k}, QV.ord c = QV.ord d → c.atPos r = none →
      d.atPos s = none → r = s := by
    intro c d r s e h1 h2; cases e; exact c.inj _ _ (h1.trans h2.symm)
  have gu := g_first hk ht u
  have gv := g_first hk ht v
  cases p <;> cases q <;> simp only [E, vA, vH, vB, vD] at h
  case a.a => exact ⟨rfl, X.ext (by simpa using h)⟩
  case h.h => exact ⟨rfl, X.ext (by simpa using h)⟩
  case b.b => exact ⟨rfl, X.ext (g_inj (by simpa using h))⟩
  case d.d i j =>
    have := Option.some.inj (sl h (dB_at i u) (dB_at j v))
    subst this
    exact ⟨rfl, dB_inj (by simpa using h)⟩
  case a.b => cases sl h u.2 gv
  case b.a => cases sl h gu v.2
  case a.d j => cases sl h u.2 (dB_at j v)
  case d.a j => cases sl h (dB_at j u) v.2
  case b.d j => exact absurd (Option.some.inj (sl h gu (dB_at j v))).symm hq
  case d.b j => exact absurd (Option.some.inj (sl h (dB_at j u) gv)) hp
  all_goals cases h

theorem nodup_tags (hk : 4 ≤ k) {t : Board k} (ht : Small t) {xs : List (X k)} (nx : xs.Nodup) :
    ∀ {T : List (Tag k)}, T.Nodup → (∀ p ∈ T, Good hk p) →
      (T.flatMap fun p => xs.map (E t p)).Nodup
  | [], _, _ => by simp
  | p::T, h, g => by
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, nodup_tags hk ht nx h.2 fun q hq => g q (.tail _ hq), ?_⟩
    · exact List.Pairwise.map _ (fun a b h e => h (E_inj hk ht (g p (.head _)) (g p (.head _)) e).2) nx
    · intro c hc d hd e
      subst e
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hc
      obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
      obtain ⟨v, _, e⟩ := List.mem_map.1 hd
      have := (E_inj hk ht (g q (.tail _ hq)) (g p (.head _)) e).1
      exact h.1 (this ▸ hq)

theorem E_onto (hk : 4 ≤ k) {t : Board k} (ht : Small t) (q : QV k) :
    ∃ p u, Good hk p ∧ E t p u = q := by
  cases q with
  | add a h => exact ⟨.h, ⟨a,h⟩, trivial, rfl⟩
  | ord a =>
    obtain ⟨s, hs⟩ := a.onto none
    cases s with
    | none => exact ⟨.a, ⟨a,hs⟩, trivial, rfl⟩
    | some j =>
      by_cases e : j = fst hk
      · subst e
        have h0 : (mul (inv t) (mul a (cyc k))).atPos none = none := by
          rw [mul_apply, mul_apply, cyc_none hk, hs]
          have := inv_apply t none
          rwa [ht.fix] at this
        refine ⟨.b, ⟨_, h0⟩, trivial, ?_⟩
        simp only [E, vB, g, mul_assoc]
        rw [← cyc_inv, mul_inv, mul_one, mul_inv_cancel]
      · exact ⟨.d j, rd j a hs, e, congrArg QV.ord (dB_rd j a hs)⟩

/-- The layers 3, ..., k-1 of the manuscript. -/
def mid (k : Nat) (hk : 4 ≤ k) : List (Fin k) := (List.finRange (k-3)).map fun i => ⟨i.val+2, by omega⟩

theorem fact_big : ∀ k, 4 ≤ k → 12*k ≤ fact k + 24 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 3
    · subst h; decide
    · have := ih (by omega)
      rw [fact, Nat.add_mul k 1]
      have : 4 * fact k ≤ k * fact k := Nat.mul_le_mul_right _ (by omega)
      omega

theorem trail_of_seg {t : Board k} {p q : QV k} {l v} (h : Seg (Step t) p l q v) :
    ∃ l', l = p :: l' ∧ Trail t l v ∧ ∀ h, l.getLast h = q := by
  induction h with
  | one p => exact ⟨[], rfl, .one p, fun _ => rfl⟩
  | cons e _ ih =>
    obtain ⟨l', rfl, tr, la⟩ := ih
    exact ⟨_, rfl, .cons e tr, fun _ => by rw [List.getLast_cons (by simp)]; exact la _⟩

/-- **The quotient cycle.** For every admissible relabeling of the right parity
there is a Hamilton cycle of the quotient whose total voltage is 1. -/
theorem quotient_cycle (hk : 4 ≤ k) (t : Board k) (ht : Small t) (pt : parity t = k % 2) :
    ∃ l, QCycle t l 1 := by
  obtain ⟨x0, x00, bad⟩ := exists_x hk t
  let x : X k := ⟨x0, x00⟩
  let w : X k := rd (fst hk) (g t x0) (g_first hk ht x)
  let z : X k := rd (snd hk) (g t (g t x0)) (g_second hk ht x)
  have ew : dB (fst hk) w = g t x0 := dB_rd _ _ _
  have ez : dB (snd hk) z = g t (g t x0) := dB_rd _ _ _
  have pw : par w = !par x := by
    rw [par_flip]; have h := congrArg parity ew
    rw [parity_dB, parity_g hk pt] at h
    have := parity_lt w.1; show parity x0 ≠ _; omega
  have pz : par z = !par x := by
    rw [par_flip]; have h := congrArg parity ez
    rw [parity_dB, parity_g hk pt, parity_g hk pt] at h
    have := parity_lt z.1; show parity x0 ≠ _; omega
  -- `w` disagrees with `x` in three slots
  have dis : ∀ s (h : s < 3), w.1.atPos (some ⟨s+1, by omega⟩) ≠ x0.atPos (some ⟨s+1, by omega⟩) := by
    intro s h
    have : w.1.atPos (some ⟨s+1, by omega⟩) = t.atPos (x0.atPos (some ⟨s, by omega⟩)) := by
      show (mul (g t x0) (tau (fst hk))).atPos _ = _
      rw [mul_apply, tau_apply, swap_other (by simp [fst]), ← cyc_some (i := ⟨s, by omega⟩) rfl, g_cyc]
    rw [this]; exact bad s h
  have nadj : ¬ R hk x w := by
    intro h
    obtain ⟨i, _, e⟩ := R_form hk h
    have ag : ∀ s : Fin k, s ≠ lst hk → s ≠ i → w.1.atPos (some s) = x0.atPos (some s) := by
      intro s h1 h2
      rw [e, mul_apply, exch_other (by simpa using h1) (by simpa using h2)]
    have one : ∀ s (h : s < 3), (⟨s+1, by omega⟩ : Fin k) = lst hk ∨ (⟨s+1, by omega⟩ : Fin k) = i := by
      intro s h
      by_cases h1 : (⟨s+1, by omega⟩ : Fin k) = lst hk
      · exact .inl h1
      · by_cases h2 : (⟨s+1, by omega⟩ : Fin k) = i
        · exact .inr h2
        · exact absurd (ag _ h1 h2) (dis s h)
    have o0 := one 0 (by omega); have o1 := one 1 (by omega); have o2 := one 2 (by omega)
    simp only [lst, Fin.ext_iff] at o0 o1 o2
    omega
  obtain ⟨l, nd, all, ch, cl, len⟩ := ham hk x
  have d := data hk t
  have big := fact_big k hk
  have ev : (x :: l).length % 2 = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, (x::l).getLast? = some b := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have h1 := ch_par d.flip ch rfl hb
    have h2 := d.flip _ _ (cl b hb)
    have : ¬ (x :: l).length % 2 = 1 := by
      rw [← h1]; intro h; rw [h] at h2; cases hh : par x <;> simp [hh] at h2
    omega
  obtain ⟨x',e,f,s,F,S,perm,r1,r2,r3,F0,cF,eF,lF,S0,cS,eS,lS,ps⟩ :=
    skel (N := 6*(k-3)) d.symm d.flip (by omega) (List.Perm.refl (x :: l)) ch cl (all w) pw nadj ev
      (by rw [len]; omega)
  obtain ⟨j, js, hj⟩ : ∃ j js, mid k hk = j :: js := by
    cases h : mid k hk with
    | nil => have := congrArg List.length h; simp [mid] at this; omega
    | cons j js => exact ⟨j, js, rfl⟩
  have lj : js.length + 1 = k-3 := by
    have := congrArg List.length hj; simpa [mid] using this.symm
  have lace : ∀ j a b, par b = !par a → ∃ l', Seg (Step t) (vD j a) l' (vD j b) 0 ∧
      l'.Perm ((x :: l).map (vD j)) := by
    intro j a b h
    obtain ⟨q,h1,h2,h3,h4,h5,_⟩ := layer hk j a b h
    refine ⟨(q.map (dB j)).map .ord, seg_of_walk t _ _ _ (by rw [List.head?_map, h1]; rfl)
      (by rw [List.getLast?_map, h2]; rfl) h5, ?_⟩
    rw [List.map_map]
    classical
    exact (perm_of_nodup h3 nd fun u => ⟨fun _ => all u, fun _ => h4 u⟩).map _
  obtain ⟨out, sg, last, pp⟩ := assemble d vD (x :: l) (fun j a => flat ⟨j, edge_iff.2 rfl⟩)
    (fun j a => flat (Adj.symm ⟨j, edge_iff.2 rfl⟩)) lace js j (snd hk) x x' w e f s z F S
    perm r1 r2 r3 F0 cF eF lF S0 cS eS (by rw [lj]; exact lS) ps pw pz
    (flat (Adj.symm ⟨fst hk, edge_iff.2 ew.symm⟩))
    (by have := Step.up (t := t) x.1 x.2 2
        rw [gz_two hk] at this
        show Step t (.ord (dB (snd hk) z)) _ _
        rw [ez]; exact this)
  -- all tags, each once
  let T : List (Tag k) := [.a, .h, .b, .d (lst hk)] ++ ((snd hk) :: mid k hk).map .d
  have eT : Frame.full vA vH (vB t) (vD (lst hk)) (x :: l) ++
      ((snd hk)::j::js).flatMap (fun j => (x :: l).map (vD j)) =
      T.flatMap fun p => (x :: l).map (E t p) := by
    rw [← hj]
    simp only [T, Frame.full, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, E]
  have mT : ∀ i : Fin k, i ≠ fst hk → Tag.d i ∈ T := by
    intro i hi
    have hi : i.val ≠ 0 := fun e => hi (Fin.ext e)
    by_cases h1 : i.val = k-1
    · have : i = lst hk := Fin.ext h1
      subst this; simp [T]
    by_cases h2 : i.val = 1
    · have : i = snd hk := Fin.ext h2
      subst this; simp [T]
    have : i ∈ mid k hk := List.mem_map.2 ⟨⟨i.val-2, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
    exact List.mem_append_right _ (List.mem_map.2 ⟨i, .tail _ this, rfl⟩)
  have midv : ∀ i ∈ mid k hk, 2 ≤ i.val ∧ i.val < k-1 := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
    simp; omega
  have nT : T.Nodup := by
    have nm : (mid k hk).Nodup :=
      List.Pairwise.map _ (fun a b h e => h (Fin.ext (by simpa using congrArg Fin.val e))) (nodup_finRange _)
    have n1 : ((snd hk) :: mid k hk).Nodup :=
      List.nodup_cons.2 ⟨fun h => by have := (midv _ h).1; simp [snd] at this, nm⟩
    have n2 : (((snd hk) :: mid k hk).map Tag.d).Nodup :=
      List.Pairwise.map _ (fun a b h e => h (by simpa using e)) n1
    have n3 : Tag.d (lst hk) ∉ ((snd hk) :: mid k hk).map Tag.d := by
      intro h
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h
      cases e
      rcases List.mem_cons.1 hi with hi | hi
      · simp [snd, lst, Fin.ext_iff] at hi; omega
      · have := (midv _ hi).2; simp [lst] at this
    simp only [T, List.cons_append, List.nil_append, List.nodup_cons]
    exact ⟨by simp, by simp, by simp, n3, n2⟩
  have gT : ∀ p ∈ T, Good hk p := by
    intro p hp
    cases p with
    | d i =>
      intro e; subst e
      simp only [T, List.mem_append, List.mem_map] at hp
      rcases hp with hp | ⟨i, hi, e⟩
      · simp [lst, fst] at hp; omega
      · cases e
        rcases List.mem_cons.1 hi with hi | hi
        · simp [fst, snd, Fin.ext_iff] at hi
        · have := (midv _ hi).1; simp [fst] at this
    | _ => trivial
  rw [eT] at pp
  obtain ⟨out', ho, tr, la⟩ := trail_of_seg sg
  subst ho
  refine ⟨_, pp.symm.nodup (nodup_tags hk ht nd nT gT), fun q => pp.mem_iff.2 ?_,
    by simp, 1, 0, tr, by rw [la]; exact last, rfl⟩
  obtain ⟨p, u, gp, rfl⟩ := E_onto hk ht q
  refine List.mem_flatMap.2 ⟨p, ?_, List.mem_map.2 ⟨u, all u, rfl⟩⟩
  cases p with
  | d i => exact mT i gp
  | _ => simp [T]
end P63.D
#print axioms P63.D.quotient_cycle

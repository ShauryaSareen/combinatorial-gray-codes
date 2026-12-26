import LaceBase
/-! The recursive step, and Lemma 2 for every number of letters. -/
set_option linter.unusedSectionVars false
namespace Lace
variable {P L : Type} [DecidableEq P] [DecidableEq L] {c : P} {A : List P}

/-- Joining two laced paths on disjoint sets by an edge. -/
theorem Laced.join {V : Type} {E : V → V → Prop} {X Y : V → Prop} {a b a' b' : V}
    {s t : List Nat} {p q : List V} {G H : List (List V)}
    (hp : Laced E X a b s p G) (hq : Laced E Y a' b' t q H) (e : E b a')
    (dis : ∀ x, X x → Y x → False) :
    Laced E (fun x => X x ∨ Y x) a b' (s ++ t) (p ++ q) (G ++ H) where
  first := by rw [List.head?_append, hp.first]; rfl
  last := by rw [List.getLast?_append, hq.last]; rfl
  nodup := List.nodup_append.2 ⟨hp.nodup, hq.nodup, fun x hx y hy e =>
    dis x ((hp.cover x).1 hx) ((hq.cover x).1 (e ▸ hy))⟩
  cover x := by rw [List.mem_append, hp.cover, hq.cover]
  chain := chain_append hp.chain hq.chain (by
    intro x y hx hy
    rw [hp.last] at hx; rw [hq.first] at hy
    cases hx; cases hy; exact e)
  even := by have := hp.even; have := hq.even; rw [List.length_append]; omega
  sizes := by rw [List.map_append, hp.sizes, hq.sizes]
  disjoint := by
    rw [List.flatten_append]
    refine List.nodup_append.2 ⟨hp.disjoint, hq.disjoint, fun x hx y hy e => ?_⟩
    obtain ⟨g, hg, xg⟩ := List.mem_flatten.1 hx
    obtain ⟨g', hg', yg⟩ := List.mem_flatten.1 hy
    exact dis x ((hp.cover x).1 (hp.within g hg x xg))
      ((hq.cover x).1 (hq.within g' hg' x (e ▸ yg)))
  edges g hg := (List.mem_append.1 hg).elim (hp.edges g) (hq.edges g)
  closed g hg := (List.mem_append.1 hg).elim (hp.closed g) (hq.closed g)
  within g hg x hx := List.mem_append.2 ((List.mem_append.1 hg).elim
    (fun h => .inl (hp.within g h x hx)) (fun h => .inr (hq.within g h x hx)))
  support g hg a b hab := by
    rw [pairs_append _ _ hp.even, List.mem_append, List.mem_append]
    rcases List.mem_append.1 hg with h | h
    · rcases hp.support g h a b hab with r | r
      · exact .inl (.inl r)
      · exact .inr (.inl r)
    · rcases hq.support g h a b hab with r | r
      · exact .inl (.inr r)
      · exact .inr (.inr r)

theorem Laced.mono {V : Type} {E F : V → V → Prop} {X Y : V → Prop} {a b : V}
    {s : List Nat} {p : List V} {G : List (List V)}
    (h : Laced E X a b s p G) (hE : ∀ x y, E x y → F x y) (hX : ∀ x, X x ↔ Y x) :
    Laced F Y a b s p G :=
  { h with
    cover := fun x => (h.cover x).trans (hX x)
    chain := chain_mono hE h.chain
    edges := fun g hg => chain_mono hE (h.edges g hg)
    closed := fun g hg a b ha hb => hE _ _ (h.closed g hg a b ha hb) }

/-- Bridges: any two letters at `h` and at the center, with prescribed parity. -/
theorem bridge {u : P → L} {par : (P → L) → Bool} {h : P}
    (nd : (c :: A).Nodup) (long : 4 ≤ A.length)
    (flip : ∀ x, Region c A u x → ∀ i, i ∈ A → par (sw c i x) = !par x)
    (hh : h ∈ A) {a b : L} (ha : a ∈ (c :: A).map u) (hb : b ∈ (c :: A).map u) (ne : a ≠ b)
    (t : Bool) : ∃ z, Region c A u z ∧ z h = a ∧ z c = b ∧ par z = t := by
  have hc : c ∉ A := (List.nodup_cons.1 nd).1
  have hhc : h ≠ c := fun e => hc (e ▸ hh)
  have ndA : A.Nodup := (List.nodup_cons.1 nd).2
  have st : ∀ x, Region c A u x → ∀ i, i ∈ A → Region c A u (sw c i x) := fun x hx i hi =>
    region_trans hx (region_sw nd x hi)
  have find : ∀ x, Region c A u x → ∀ l, l ∈ (c :: A).map u → x c = l ∨ ∃ q, q ∈ A ∧ x q = l := by
    intro x hx l hl
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (hx.2.mem_iff.2 hl)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl e
    · exact .inr ⟨q, hq, e⟩
  -- put `a` at the center
  have s1 : ∃ x, Region c A u x ∧ x c = a := by
    rcases find u (region_refl u) a ha with e | ⟨q, hq, e⟩
    · exact ⟨u, region_refl u, e⟩
    · exact ⟨sw c q u, st _ (region_refl u) q hq, by rw [sw_c, e]⟩
  obtain ⟨x, hx, xa⟩ := s1
  -- then at `h`
  have hy := st x hx h hh
  have ya : sw c h x h = a := by rw [sw_i, xa]
  -- then `b` at the center
  have s2 : ∃ z, Region c A u z ∧ z h = a ∧ z c = b := by
    rcases find _ hy b hb with e | ⟨q, hq, e⟩
    · exact ⟨_, hy, ya, e⟩
    · have : h ≠ q := by rintro rfl; exact ne (ya.symm.trans e)
      exact ⟨sw c q (sw c h x), st _ hy q hq, by rw [sw_ne _ _ _ _ hhc this, ya], by rw [sw_c, e]⟩
  obtain ⟨z, hz, za, zb⟩ := s2
  by_cases pt : par z = t
  · exact ⟨z, hz, za, zb, pt⟩
  -- two further leaves are exchanged through the center
  have two : ∃ p q, p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ p ≠ h ∧ q ≠ h := by
    have l : 3 ≤ (A.erase h).length := by rw [List.length_erase_of_mem hh]; omega
    have n := ndA.erase h
    have mem := fun p => ndA.mem_erase_iff (a := p) (b := h)
    match he : A.erase h, l with
    | p :: q :: r, _ =>
      rw [he] at n mem
      have p1 := (mem p).1 (by simp)
      have q1 := (mem q).1 (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      exact ⟨p, q, p1.2, q1.2, n.1.1, p1.1, q1.1⟩
  obtain ⟨p, q, hp, hq, pq, ph, qh⟩ := two
  have pc : p ≠ c := fun e => hc (e ▸ hp)
  have qc : q ≠ c := fun e => hc (e ▸ hq)
  have h1 := st z hz p hp
  have h2 := st _ h1 q hq
  refine ⟨sw c p (sw c q (sw c p z)), st _ h2 p hp, ?_, ?_, ?_⟩
  · rw [sw_ne _ _ _ _ hhc ph.symm, sw_ne _ _ _ _ hhc qh.symm, sw_ne _ _ _ _ hhc ph.symm, za]
  · rw [sw_c, sw_ne _ _ _ _ pc pq, sw_i, zb]
  · rw [flip _ h2 p hp, flip _ h1 q hq, flip _ hz p hp]
    cases hz : par z <;> cases t <;> simp_all

/-- The layers of a fixed leaf `h`, in any order of its letters from the letter
at the start to the letter at the end. -/
theorem layers {u v : P → L} {par : (P → L) → Bool} {h : P} {K : Nat}
    (nd : (c :: A).Nodup) (long : 4 ≤ A.length)
    (flip : ∀ x, Region c A u x → ∀ i, i ∈ A → par (sw c i x) = !par x)
    (hh : h ∈ A) (hv : Region c A u v)
    (ih : ∀ s z, Region c A u s → Region c (A.erase h) s z → par s ≠ par z →
      ∀ sizes : List Nat, (∀ s, s ∈ sizes → s = 6 ∨ s = 8) → sizes.length ≤ K →
      ∃ p G, Laced (Adj c (A.erase h)) (Region c (A.erase h) s) s z sizes p G ∧
        p.length = 24 * K) :
    ∀ (rest : List L) (a : L) (s : P → L) (sizes : List Nat), Region c A u s → s h = a →
      (a :: rest).Nodup → (∀ b, b ∈ rest → b ∈ (c :: A).map u) →
      (a :: rest).getLast? = some (v h) → par s ≠ par v →
      (∀ s, s ∈ sizes → s = 6 ∨ s = 8) → sizes.length ≤ (rest.length + 1) * K →
      ∃ p G, Laced (Adj c A) (fun x => Region c A u x ∧ x h ∈ a :: rest) s v sizes p G ∧
        p.length = (rest.length + 1) * (24 * K) := by
  have hhc : h ≠ c := fun e => (List.nodup_cons.1 nd).1 (e ▸ hh)
  have mono : ∀ x y : P → L, Adj c (A.erase h) x y → Adj c A x y :=
    fun x y ⟨i, hi, e⟩ => ⟨i, List.mem_of_mem_erase hi, e⟩
  intro rest
  induction rest with
  | nil =>
    intro a s sizes hs sa _ _ la opp hsz cap
    have la : a = v h := by simpa using la
    obtain ⟨p, G, l, len⟩ := ih s v hs
      ((region_layer nd hh hs).2 ⟨hv, by rw [sa, la]⟩) opp sizes hsz (by simpa using cap)
    refine ⟨p, G, l.mono mono fun x => ?_, by simpa using len⟩
    rw [region_layer nd hh hs, List.mem_singleton, sa]
  | cons b rest rec =>
    intro a s sizes hs sa ndl inl la opp hsz cap
    have ab : a ≠ b := fun e => (List.nodup_cons.1 ndl).1 (e ▸ .head _)
    have ha : a ∈ (c :: A).map u := hs.2.mem_iff.1 (List.mem_map.2 ⟨h, .tail _ hh, sa⟩)
    obtain ⟨z, hz, za, zb, pz⟩ := bridge nd long flip hh ha (inl b (.head _)) ab (!par s)
    obtain ⟨p, G, l, len⟩ := ih s z hs ((region_layer nd hh hs).2 ⟨hz, by rw [za, sa]⟩)
      (by rw [pz]; cases par s <;> simp) (sizes.take K)
      (fun s hs => hsz s (List.mem_of_mem_take hs)) (by rw [List.length_take]; omega)
    have hy : Region c A u (sw c h z) := region_trans hz (region_sw nd z hh)
    obtain ⟨q, H, l', len'⟩ := rec b (sw c h z) (sizes.drop K) hy (by rw [sw_i, zb])
      (List.nodup_cons.1 ndl).2 (fun b hb => inl b (.tail _ hb))
      (by simpa [List.getLast?_cons_cons] using la)
      (by rw [flip z hz h hh, pz, Bool.not_not]; exact opp)
      (fun s hs => hsz s (List.mem_of_mem_drop hs))
      (by
        rw [List.length_drop]
        have : (List.length (b :: rest) + 1) * K = (rest.length + 1) * K + K := by
          rw [List.length_cons, Nat.add_mul (rest.length + 1) 1 K, Nat.one_mul]
        omega)
    have j := (l.mono mono fun _ => Iff.rfl).join l' ⟨h, hh, rfl⟩ (by
      intro x h1 h2
      have := ((region_layer nd hh hs).1 h1).2
      rw [sa] at this
      exact (List.nodup_cons.1 ndl).1 (this ▸ h2.2))
    rw [List.take_append_drop] at j
    refine ⟨p ++ q, G ++ H, j.mono (fun _ _ h => h) fun x => ?_, ?_⟩
    · rw [region_layer nd hh hs, sa, List.mem_cons (b := a)]
      constructor
      · rintro (⟨r, e⟩ | ⟨r, e⟩)
        · exact ⟨r, .inl e⟩
        · exact ⟨r, .inr e⟩
      · rintro ⟨r, e | e⟩
        · exact .inl ⟨r, e⟩
        · exact .inr ⟨r, e⟩
    · rw [List.length_append, len, len', List.length_cons,
        Nat.add_mul (rest.length + 1) 1, Nat.one_mul, Nat.add_comm]

/-- The exact capacity `(n+4)!/24`. -/
def cap : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 5) * cap n

theorem fact_cap : ∀ n, fact (n + 4) = 24 * cap n
  | 0 => rfl
  | n + 1 => by
    rw [show n + 1 + 4 = (n + 4) + 1 from rfl, fact, fact_cap n, cap,
      Nat.mul_left_comm]

theorem main {par : (P → L) → Bool} : ∀ (n : Nat) (A : List P) (u v : P → L) (sizes : List Nat),
    A.length = n + 3 → (c :: A).Nodup → ((c :: A).map u).Nodup →
    (∀ x, Region c A u x → ∀ i, i ∈ A → par (sw c i x) = !par x) →
    Region c A u v → par u ≠ par v → (∀ s, s ∈ sizes → s = 6 ∨ s = 8) → sizes.length ≤ cap n →
    ∃ p G, Laced (Adj c A) (Region c A u) u v sizes p G ∧ p.length = 24 * cap n := by
  intro n
  induction n with
  | zero =>
    intro A u v sizes len nd nu flip hv opp hs hc
    match A, len with
    | [i,j,k], _ => exact four nd nu par flip v hv opp sizes hs hc
  | succ n ih =>
    intro A u v sizes len nd nu flip hv opp hs hc
    -- a leaf where the endpoints differ
    have diff : ∃ h, h ∈ A ∧ u h ≠ v h := by
      refine Classical.byContradiction fun no => opp (congrArg par ?_)
      have same : ∀ h, h ∈ A → u h = v h := fun h hh =>
        Classical.byContradiction fun e => no ⟨h, hh, e⟩
      have e : A.map u = A.map v := List.map_congr_left same
      have q := hv.2
      rw [List.map_cons, List.map_cons, e] at q
      have uc : u c = v c := by
        have q2 := (List.perm_append_right_iff (l₁ := [v c]) (l₂ := [u c]) (A.map v)).1 q
        simpa using (List.perm_singleton.1 q2).symm
      funext p
      by_cases hp : p ∈ c :: A
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact uc
        · exact same p hp
      · exact (hv.1 p hp).symm
    obtain ⟨h, hh, ne⟩ := diff
    -- the letters, start letter first and end letter last
    let S := (c :: A).map u
    have ma : u h ∈ S := List.mem_map.2 ⟨h, .tail _ hh, rfl⟩
    have mb : v h ∈ S := hv.2.mem_iff.1 (List.mem_map.2 ⟨h, .tail _ hh, rfl⟩)
    have mb' : v h ∈ S.erase (u h) := (nu.mem_erase_iff).2 ⟨ne.symm, mb⟩
    let rest := (S.erase (u h)).erase (v h) ++ [v h]
    have order : S.Perm (u h :: rest) :=
      (List.perm_cons_erase ma).trans
        (((List.perm_cons_erase mb').trans (List.perm_append_singleton _ _).symm).cons _)
    have lr : rest.length + 1 = n + 5 := by
      have := order.length_eq
      simp only [List.length_cons, S, List.length_map, len] at this
      omega
    obtain ⟨p, G, l, lp⟩ := layers (K := cap n) nd (by omega) flip hh hv
      (fun s z hs hz op sizes hsz cp => by
        have sub : ∀ x, Region c (A.erase h) s x → Region c A u x :=
          fun x hx => ((region_layer nd hh hs).1 hx).1
        have pa : (c :: A).Perm (h :: c :: A.erase h) :=
          ((List.perm_cons_erase hh).cons c).trans (.swap _ _ _)
        refine ih (A.erase h) s z sizes (by rw [List.length_erase_of_mem hh]; omega)
          (List.nodup_cons.1 (pa.nodup nd)).2 ?_
          (fun x hx i hi => flip x (sub x hx) i (List.mem_of_mem_erase hi)) hz op hsz cp
        have := (pa.map s).nodup (hs.2.symm.nodup nu)
        exact (List.nodup_cons.1 this).2)
      rest (u h) u sizes (region_refl u) rfl (order.nodup nu)
      (fun b hb => order.mem_iff.2 (.tail _ hb))
      (by
        show (u h :: ((S.erase (u h)).erase (v h) ++ [v h])).getLast? = _
        rw [← List.cons_append, List.getLast?_append]; rfl)
      opp hs (by rw [lr]; exact hc)
    refine ⟨p, G, l.mono (fun _ _ h => h) fun x => ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩, ?_⟩
    · exact order.mem_iff.1 (hx.2.mem_iff.1 (List.mem_map.2 ⟨h, .tail _ hh, rfl⟩))
    · rw [lp, lr, cap, Nat.mul_left_comm]

/-- Lemma 2 of the manuscript. -/
theorem lemma2 : Statement := by
  intro P L _ _ c A u v par sizes nd long nu flip hv opp hs hc
  obtain ⟨n, hn⟩ : ∃ n, A.length = n + 3 := ⟨A.length - 3, by simp at long; omega⟩
  have e : (c :: A).length = n + 4 := by simp [hn]
  rw [e, fact_cap, Nat.mul_div_cancel_left _ (by decide)] at hc
  rw [e, fact_cap]
  exact main n A u v sizes hn nd nu flip hv opp hs hc

/-- Hamilton paths avoiding one letter `z` at leaf `h` (no requests). When the
two ends are adjacent through `h` this closes to a cycle, as needed for `V`. -/
theorem avoid (A : List P) (u v : P → L) (par : (P → L) → Bool) (h : P) (z : L)
    (nd : (c :: A).Nodup) (long : 4 ≤ A.length) (nu : ((c :: A).map u).Nodup)
    (flip : ∀ x, Region c A u x → ∀ i, i ∈ A → par (sw c i x) = !par x)
    (hv : Region c A u v) (opp : par u ≠ par v) (hh : h ∈ A) (hz : z ∈ (c :: A).map u)
    (ne : u h ≠ v h) (nuz : u h ≠ z) (nvz : v h ≠ z) :
    ∃ p G, Laced (Adj c A) (fun x => Region c A u x ∧ x h ≠ z) u v [] p G ∧
      p.length = A.length * fact A.length := by
  obtain ⟨n, hn⟩ : ∃ n, A.length = n + 4 := ⟨A.length - 4, by omega⟩
  let S := (c :: A).map u
  have ma : u h ∈ S := List.mem_map.2 ⟨h, .tail _ hh, rfl⟩
  have mb : v h ∈ S := hv.2.mem_iff.1 (List.mem_map.2 ⟨h, .tail _ hh, rfl⟩)
  have nz : (S.erase z).Nodup := nu.erase z
  have ma' : u h ∈ S.erase z := (nu.mem_erase_iff).2 ⟨nuz, ma⟩
  have mb' : v h ∈ (S.erase z).erase (u h) :=
    (nz.mem_erase_iff).2 ⟨ne.symm, (nu.mem_erase_iff).2 ⟨nvz, mb⟩⟩
  let rest := ((S.erase z).erase (u h)).erase (v h) ++ [v h]
  have order : (S.erase z).Perm (u h :: rest) :=
    (List.perm_cons_erase ma').trans
      (((List.perm_cons_erase mb').trans (List.perm_append_singleton _ _).symm).cons _)
  have lr : rest.length + 1 = n + 4 := by
    have := order.length_eq
    rw [List.length_erase_of_mem hz] at this
    simp only [List.length_cons, S, List.length_map, hn] at this
    omega
  have pa : (c :: A).Perm (h :: c :: A.erase h) :=
    ((List.perm_cons_erase hh).cons c).trans (.swap _ _ _)
  obtain ⟨p, G, l, lp⟩ := layers (K := cap n) nd long flip hh hv
    (fun s w hs hw op sizes hsz cp => by
      have sub : ∀ x, Region c (A.erase h) s x → Region c A u x :=
        fun x hx => ((region_layer nd hh hs).1 hx).1
      refine main n (A.erase h) s w sizes (by rw [List.length_erase_of_mem hh]; omega)
        (List.nodup_cons.1 (pa.nodup nd)).2 ?_
        (fun x hx i hi => flip x (sub x hx) i (List.mem_of_mem_erase hi)) hw op hsz cp
      have := (pa.map s).nodup (hs.2.symm.nodup nu)
      exact (List.nodup_cons.1 this).2)
    rest (u h) u [] (region_refl u) rfl (order.nodup nz)
    (fun b hb => List.mem_of_mem_erase (order.mem_iff.2 (.tail _ hb)))
    (by
      show (u h :: (((S.erase z).erase (u h)).erase (v h) ++ [v h])).getLast? = _
      rw [← List.cons_append, List.getLast?_append]; rfl)
    opp (by simp) (Nat.zero_le _)
  refine ⟨p, G, l.mono (fun _ _ h => h) fun x => ?_, ?_⟩
  · constructor
    · exact fun hx => ⟨hx.1, ((nu.mem_erase_iff).1 (order.mem_iff.2 hx.2)).1⟩
    · exact fun hx => ⟨hx.1, order.mem_iff.1 ((nu.mem_erase_iff).2
        ⟨hx.2, hx.1.2.mem_iff.1 (List.mem_map.2 ⟨h, .tail _ hh, rfl⟩)⟩)⟩
  · rw [lp, lr, hn, fact_cap]
end Lace
#print axioms Lace.lemma2
#print axioms Lace.avoid

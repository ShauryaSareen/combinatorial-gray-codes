import Lace
import Parity
/-!
# Lemma 2 on boards

`frozen_laceability`: the lemma inside a layer, where every leaf outside `A`
keeps its letter. `supportedLaceability`: the whole star graph.
-/
namespace P63
open Star
variable {m : Nat}

def leaves (A : List (Fin m)) : List (Slot m) := A.map some

/-- `x` agrees with `a` on every leaf outside `A`. -/
def SameLayer (A : List (Fin m)) (a x : Board m) : Prop :=
  ∀ i, i ∉ A → x.atPos (some i) = a.atPos (some i)

theorem mem_leaves {A : List (Fin m)} {i : Fin m} : some i ∈ leaves A ↔ i ∈ A := by
  simp [leaves]
theorem none_leaves {A : List (Fin m)} : none ∉ leaves A := by simp [leaves]
theorem nodup_leaves {A : List (Fin m)} (h : A.Nodup) : (none :: leaves A).Nodup :=
  List.nodup_cons.2 ⟨none_leaves, Lace.nodup_map h fun _ _ _ _ e => Option.some.inj e⟩

theorem sw_edge (x y : Board m) (i : Fin m) :
    Edge x y i ↔ y.atPos = Lace.sw none (some i) x.atPos := by
  have key : ∀ a, Lace.sw none (some i) x.atPos a = x.atPos (swap i a) := by
    intro a
    cases a with
    | none => simp [Lace.sw, swap]
    | some k => by_cases h : k = i <;> simp [Lace.sw, swap, h]
  rw [edge_iff]
  constructor
  · rintro rfl; funext a; rw [key]; rfl
  · intro h; apply Board.ext; intro a; rw [h, key]; rfl

theorem region_iff {A : List (Fin m)} (nd : A.Nodup) (a x : Board m) :
    Lace.Region none (leaves A) a.atPos x.atPos ↔ SameLayer A a x := by
  constructor
  · intro h i hi
    exact h.1 _ (by simpa [leaves] using hi)
  · intro h
    have out : ∀ p, p ∉ none :: leaves A → x.atPos p = a.atPos p := by
      intro p hp
      cases p with
      | none => exact absurd (.head _) hp
      | some i => exact h i fun e => hp (.tail _ (mem_leaves.2 e))
    have nm : ∀ y : Board m, ((none :: leaves A).map y.atPos).Nodup := fun y =>
      Lace.nodup_map (nodup_leaves nd) fun p _ q _ e => y.inj p q e
    refine ⟨out, perm_of_nodup (nm x) (nm a) ?_⟩
    have one : ∀ y z : Board m, (∀ p, p ∉ none :: leaves A → y.atPos p = z.atPos p) →
        ∀ l, l ∈ (none :: leaves A).map y.atPos → l ∈ (none :: leaves A).map z.atPos := by
      intro y z o l hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
      obtain ⟨q, hq⟩ := z.onto (y.atPos p)
      by_cases mq : q ∈ none :: leaves A
      · exact List.mem_map.2 ⟨q, mq, hq⟩
      · have := y.inj q p ((o q mq).trans hq)
        exact absurd (this ▸ hp) mq
    exact fun l => ⟨one x a out l, one a x (fun p hp => (out p hp).symm) l⟩

/-- A word in the region of a board is a board. -/
theorem region_board {A : List (Fin m)} (a : Board m) (f : Slot m → Slot m)
    (h : Lace.Region none (leaves A) a.atPos f) (nd : A.Nodup) : ∃ x : Board m, x.atPos = f := by
  have nm : ((none :: leaves A).map a.atPos).Nodup :=
    Lace.nodup_map (nodup_leaves nd) fun p _ q _ e => a.inj p q e
  have nf := h.2.symm.nodup nm
  have cross : ∀ p q, p ∈ none :: leaves A → q ∉ none :: leaves A → f p = f q → False := by
    intro p q hp hq e
    obtain ⟨r, hr, k⟩ := List.mem_map.1 (h.2.mem_iff.1 (List.mem_map.2 ⟨p, hp, rfl⟩))
    have := a.inj r q (k.trans (e.trans (h.1 q hq)))
    exact hq (this ▸ hr)
  refine ⟨⟨f, ?_, ?_⟩, rfl⟩
  · intro p q e
    by_cases hp : p ∈ none :: leaves A <;> by_cases hq : q ∈ none :: leaves A
    · exact Lace.inj_of_nodup nf p hp q hq e
    · exact (cross p q hp hq e).elim
    · exact (cross q p hq hp e.symm).elim
    · exact a.inj p q ((h.1 p hp).symm.trans (e.trans (h.1 q hq)))
  · intro b
    obtain ⟨p, rfl⟩ := a.onto b
    by_cases hp : p ∈ none :: leaves A
    · obtain ⟨q, _, e⟩ := List.mem_map.1 (h.2.mem_iff.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
      exact ⟨q, e⟩
    · exact ⟨p, h.1 p hp⟩

/-- Every list of words that are boards is the image of a list of boards. -/
theorem lift_list : ∀ l : List (Slot m → Slot m), (∀ f, f ∈ l → ∃ x : Board m, x.atPos = f) →
    ∃ l' : List (Board m), l'.map Board.atPos = l
  | [], _ => ⟨[], rfl⟩
  | f :: l, h => by
    obtain ⟨x, hx⟩ := h f (.head _)
    obtain ⟨l', hl⟩ := lift_list l fun g hg => h g (.tail _ hg)
    exact ⟨x :: l', by rw [List.map_cons, hx, hl]⟩

theorem lift_lists : ∀ l : List (List (Slot m → Slot m)),
    (∀ g, g ∈ l → ∀ f, f ∈ g → ∃ x : Board m, x.atPos = f) →
    ∃ l' : List (List (Board m)), l'.map (List.map Board.atPos) = l
  | [], _ => ⟨[], rfl⟩
  | g :: l, h => by
    obtain ⟨x, hx⟩ := lift_list g (h g (.head _))
    obtain ⟨l', hl⟩ := lift_lists l fun g hg => h g (.tail _ hg)
    exact ⟨x :: l', by rw [List.map_cons, hx, hl]⟩

theorem at_inj {x y : Board m} (h : x.atPos = y.atPos) : x = y := Board.ext (congrFun h)

/-- Star moves restricted to the leaves in `A`. -/
def AdjIn (A : List (Fin m)) (x y : Board m) : Prop := ∃ i, i ∈ A ∧ Edge x y i

theorem adjIn {A : List (Fin m)} {x y : Board m}
    (h : Lace.Adj none (leaves A) x.atPos y.atPos) : AdjIn A x y := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact ⟨j, hj, (sw_edge x y j).2 e⟩

theorem AdjIn.adj {A : List (Fin m)} {x y : Board m} (h : AdjIn A x y) : Adj x y :=
  h.elim fun i hi => ⟨i, hi.2⟩

theorem walk_of_chain {A : List (Fin m)} : ∀ {l : List (Board m)},
    Lace.Chain (AdjIn A) l → IsWalk l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.1.adj, walk_of_chain h.2⟩

theorem chain_back {A : List (Fin m)} : ∀ {l : List (Board m)},
    Lace.Chain (Lace.Adj none (leaves A)) (l.map Board.atPos) → Lace.Chain (AdjIn A) l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨adjIn h.1, chain_back h.2⟩

/-- A Hamilton path from `a` to `b` on the set `X`, moving only leaves of `A`. -/
structure IsPathOn (A : List (Fin m)) (X : Board m → Prop) (l : List (Board m))
    (a b : Board m) : Prop where
  first : l.head? = some a
  last : l.getLast? = some b
  nodup : l.Nodup
  all : ∀ x, x ∈ l ↔ X x
  chain : Lace.Chain (AdjIn A) l
  walk : IsWalk l
  even : l.length % 2 = 0

theorem fact_eq : ∀ n, Lace.fact n = fact n
  | 0 => rfl
  | n + 1 => by rw [Lace.fact, fact, fact_eq n]

open Classical in
/-- Parity as a coloring of all words; only its values on boards matter. -/
noncomputable def color (f : Slot m → Slot m) : Bool :=
  if h : ∃ x : Board m, x.atPos = f then decide (parity (choose h) = 0) else false

theorem color_board (x : Board m) : color x.atPos = decide (parity x = 0) := by
  have h : ∃ y : Board m, y.atPos = x.atPos := ⟨x, rfl⟩
  have e : Classical.choose h = x := at_inj (Classical.choose_spec h)
  simp only [color, dif_pos h, e]

theorem color_ne {a b : Board m} (h : parity a ≠ parity b) : color a.atPos ≠ color b.atPos := by
  rw [color_board, color_board]
  have := parity_lt a; have := parity_lt b
  intro h
  simp only [decide_eq_decide] at h
  omega

theorem color_flip {A : List (Fin m)} (nd : A.Nodup) (a : Board m) (f : Slot m → Slot m)
    (hf : Lace.Region none (leaves A) a.atPos f) (i : Slot m) (hi : i ∈ leaves A) :
    color (Lace.sw none i f) = !color f := by
  obtain ⟨x, rfl⟩ := region_board a f hf nd
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
  have e : Edge x (mul x (tau j)) j := edge_iff.2 rfl
  rw [← (sw_edge x _ j).1 e, color_board, color_board, Edge.parity e]
  have := parity_lt x
  by_cases h : parity x = 0
  · simp [h]
  · have : parity x = 1 := by omega
    simp [this]

/-- Laced paths of words inside a layer are laced paths of boards. -/
theorem transfer {A : List (Fin m)} (nd : A.Nodup) {a b : Board m} {req : List Nat}
    {Y : (Slot m → Slot m) → Prop} {p : List (Slot m → Slot m)}
    {G : List (List (Slot m → Slot m))}
    (hreq : ∀ r, r ∈ req → r = 6 ∨ r = 8)
    (hY : ∀ f, Y f → Lace.Region none (leaves A) a.atPos f)
    (L : Lace.Laced (Lace.Adj none (leaves A)) Y a.atPos b.atPos req p G) :
    ∃ (l : List (Board m)) (qs : List (List (Board m))),
      IsPathOn A (fun x => Y x.atPos) l a b ∧ l.length = p.length ∧ qs.map List.length = req ∧
      (∀ q, q ∈ qs → IsPolygon q ∧ Lace.Chain (AdjIn A) q ∧ Supported l q ∧ ∀ x, x ∈ q → x ∈ l) ∧
      qs.flatten.Nodup := by
  have bd : ∀ f, f ∈ p → ∃ x : Board m, x.atPos = f := fun f hf =>
    region_board a f (hY f ((L.cover f).1 hf)) nd
  obtain ⟨l, rfl⟩ := lift_list p bd
  obtain ⟨qs, rfl⟩ := lift_lists G fun g hg f hf => bd f (L.within g hg f hf)
  have mem : ∀ {x : Board m} {k : List (Board m)}, x.atPos ∈ k.map Board.atPos ↔ x ∈ k := by
    intro x k
    constructor
    · intro h; obtain ⟨y, hy, e⟩ := List.mem_map.1 h; exact at_inj e ▸ hy
    · intro h; exact List.mem_map.2 ⟨x, h, rfl⟩
  have opt : ∀ {o : Option (Board m)} {x : Board m}, o.map Board.atPos = some x.atPos → o = some x := by
    intro o x h
    cases o with
    | none => simp at h
    | some y => rw [Option.map_some] at h; exact congrArg some (at_inj (Option.some.inj h))
  have ch := chain_back L.chain
  refine ⟨l, qs, ⟨opt (by rw [← List.head?_map]; exact L.first),
      opt (by rw [← List.getLast?_map]; exact L.last), Lace.nodup_of_map L.nodup, ?_, ch,
      walk_of_chain ch, by simpa using L.even⟩, by simp, ?_, ?_, ?_⟩
  · intro x
    rw [← L.cover, mem]
  · have := L.sizes
    rw [List.map_map] at this
    rw [← this]
    exact List.map_congr_left fun q _ => by simp
  · intro q hq
    have hq' : q.map Board.atPos ∈ qs.map (List.map Board.atPos) := List.mem_map.2 ⟨q, hq, rfl⟩
    have big : q.length = 6 ∨ q.length = 8 := hreq _ (by
      rw [← L.sizes, List.map_map]
      exact List.mem_map.2 ⟨q, hq, by simp⟩)
    have cq := chain_back (L.edges _ hq')
    refine ⟨⟨by omega, ?_, walk_of_chain cq, ?_⟩, cq, ?_, ?_⟩
    · have d := L.disjoint
      rw [← List.map_flatten] at d
      exact (List.sublist_flatten_of_mem hq).nodup (Lace.nodup_of_map d)
    · match q, big, hq' with
      | x :: t, _, hq' =>
        have hl : (x :: t).getLast? = some ((x :: t).getLast (by simp)) := List.getLast?_eq_some_getLast _
        exact ⟨x, _, rfl, hl, (adjIn (L.closed _ hq' _ _ rfl (by
          rw [List.getLast?_map, hl]; rfl))).adj⟩
    · intro i x y hx hy
      have hp : (x.atPos, y.atPos) ∈ Lace.pairs (q.map Board.atPos) :=
        Lace.mem_pairs.2 ⟨i, by rw [List.getElem?_map, hx]; rfl, by rw [List.getElem?_map, hy]; rfl⟩
      rcases L.support _ hq' _ _ hp with r | r
      · obtain ⟨j, h1, h2⟩ := Lace.mem_pairs.1 r
        rw [List.getElem?_map] at h1 h2
        exact ⟨j, .inl ⟨opt h1, opt h2⟩⟩
      · obtain ⟨j, h1, h2⟩ := Lace.mem_pairs.1 r
        rw [List.getElem?_map] at h1 h2
        exact ⟨j, .inr ⟨opt h1, opt h2⟩⟩
    · intro x hx
      exact mem.1 (L.within _ hq' _ (mem.2 hx))
  · have d := L.disjoint
    rw [← List.map_flatten] at d
    exact Lace.nodup_of_map d

/-- Lemma 2 in a layer: the leaves outside `A` keep their letters. Take `A` to be
all leaves for the whole graph. -/
theorem frozen_laceability (A : List (Fin m)) (nd : A.Nodup) (large : 3 ≤ A.length)
    (a b : Board m) (same : SameLayer A a b) (opp : parity a ≠ parity b)
    (req : List Nat) (hreq : ∀ r, r ∈ req → r = 6 ∨ r = 8)
    (capacity : req.length * 24 ≤ fact (A.length + 1)) :
    ∃ (l : List (Board m)) (qs : List (List (Board m))),
      IsPathOn A (SameLayer A a) l a b ∧ l.length = fact (A.length + 1) ∧
      qs.map List.length = req ∧
      (∀ q, q ∈ qs → IsPolygon q ∧ Lace.Chain (AdjIn A) q ∧ Supported l q ∧ ∀ x, x ∈ q → x ∈ l) ∧
      qs.flatten.Nodup := by
  have ll : (none :: leaves A).length = A.length + 1 := by simp [leaves]
  obtain ⟨p, G, L, len⟩ := Lace.lemma2 (Slot m) (Slot m) none (leaves A) a.atPos b.atPos color req
    (nodup_leaves nd) (by rw [ll]; omega)
    (Lace.nodup_map (nodup_leaves nd) fun p _ q _ e => a.inj p q e)
    (color_flip nd a) ((region_iff nd a b).2 same) (color_ne opp) hreq (by rw [ll, fact_eq]; omega)
  obtain ⟨l, qs, h, h0, h1⟩ := transfer nd hreq (fun f h => h) L
  exact ⟨l, qs, { h with all := fun x => (h.all x).trans (region_iff nd a x) },
    by rw [h0, len, ll, fact_eq], h1⟩

/-- The layer of `a` without the boards having letter `z` at leaf `h`. If `a` and
`b` are adjacent through `h`, the path closes to a cycle. -/
theorem avoid_laceability (A : List (Fin m)) (nd : A.Nodup) (large : 4 ≤ A.length)
    (a b : Board m) (same : SameLayer A a b) (opp : parity a ≠ parity b)
    (h : Fin m) (hh : h ∈ A) (z : Slot m) (hz : ∀ i, i ∉ A → a.atPos (some i) ≠ z)
    (ne : a.atPos (some h) ≠ b.atPos (some h))
    (az : a.atPos (some h) ≠ z) (bz : b.atPos (some h) ≠ z) :
    ∃ l : List (Board m),
      IsPathOn A (fun x => SameLayer A a x ∧ x.atPos (some h) ≠ z) l a b ∧
      l.length = A.length * fact A.length := by
  have mz : z ∈ (none :: leaves A).map a.atPos := by
    obtain ⟨p, hp⟩ := a.onto z
    refine List.mem_map.2 ⟨p, ?_, hp⟩
    cases p with
    | none => exact .head _
    | some i =>
      exact .tail _ (mem_leaves.2 (Classical.byContradiction fun n => hz i n hp))
  have ll : (leaves A).length = A.length := by simp [leaves]
  obtain ⟨p, G, L, len⟩ := Lace.avoid (leaves A) a.atPos b.atPos color (some h) z
    (nodup_leaves nd) (by rw [ll]; exact large)
    (Lace.nodup_map (nodup_leaves nd) fun p _ q _ e => a.inj p q e)
    (color_flip nd a) ((region_iff nd a b).2 same) (color_ne opp) (mem_leaves.2 hh) mz ne az bz
  obtain ⟨l, _, h1, h0, _⟩ := transfer nd (by simp) (fun f h => h.1) L
  exact ⟨l, { h1 with all := fun x => (h1.all x).trans (and_congr_left' (region_iff nd a x)) },
    by rw [h0, len, ll, fact_eq]⟩

/-- Plain Hamilton laceability of the layer with leaf `j` fixed (no requests). -/
theorem layer_laceability (hm : 4 ≤ m) (j : Fin m) (a b : Board m)
    (same : a.atPos (some j) = b.atPos (some j)) (opp : parity a ≠ parity b) :
    ∃ l : List (Board m), l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧
      (∀ x, x ∈ l ↔ x.atPos (some j) = a.atPos (some j)) ∧ IsWalk l ∧ l.length = fact m := by
  have nd := (nodup_finRange m).erase j
  have len : ((List.finRange m).erase j).length + 1 = m := by
    rw [List.length_erase_of_mem (List.mem_finRange j), List.length_finRange]; omega
  have key : ∀ x : Board m, SameLayer ((List.finRange m).erase j) a x ↔
      x.atPos (some j) = a.atPos (some j) := by
    intro x
    have out : ∀ i, i ∉ (List.finRange m).erase j ↔ i = j := by
      intro i
      rw [(nodup_finRange m).mem_erase_iff]
      simp [List.mem_finRange]
    exact ⟨fun h => h j ((out j).2 rfl), fun h i hi => by rw [(out i).1 hi]; exact h⟩
  obtain ⟨l, _, h, hl, _⟩ := frozen_laceability _ nd (by omega) a b ((key b).2 same.symm) opp []
    (by simp) (Nat.zero_le _)
  exact ⟨l, h.first, h.last, h.nodup, fun x => (h.all x).trans (key x), h.walk, by rw [hl, len]⟩

/-- The target in Interface.lean. -/
theorem supportedLaceability : SupportedLaceability := by
  intro m hm a b opp req hreq capacity
  have all : ∀ i : Fin m, i ∈ List.finRange m := List.mem_finRange
  obtain ⟨l, qs, h, _, h1, h2, h3⟩ := frozen_laceability (List.finRange m) (nodup_finRange m)
    (by simpa using hm) a b (fun i hi => absurd (all i) hi) opp req hreq (by simpa using capacity)
  exact ⟨l, qs, ⟨h.first, h.last, h.nodup, fun x => (h.all x).2 fun i hi => absurd (all i) hi, h.walk⟩,
    h1, fun q hq => ⟨(h2 q hq).1, (h2 q hq).2.2.1⟩, h3⟩
end P63
#print axioms P63.frozen_laceability
#print axioms P63.avoid_laceability
#print axioms P63.layer_laceability
#print axioms P63.supportedLaceability

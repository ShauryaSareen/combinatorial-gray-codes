import Enclosure
namespace Line.Gap

-- Deliberately simple exhaustive algorithm. Its purpose is computability.
def tuples {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => L.flatMap (fun a => (tuples L n).map (List.cons a))

theorem tuples_mem {α : Type} (L : List α) (n : Nat) (w : List α) :
    w ∈ tuples L n ↔ w.length=n ∧ ∀ a ∈ w, a ∈ L := by
  induction n generalizing w with
  | zero => simp [tuples]; grind
  | succ n ih =>
    cases w with
    | nil => simp [tuples]
    | cons a w =>
      simp [tuples,List.mem_flatMap,List.mem_map,ih]
      grind

def gaps (q r : Nat) := (tuples (List.range q) r).flatMap
  (fun w => (List.range (r+1)).map (fun j => (w.take j, w.drop j)))

theorem gaps_mem (q r : Nat) (x : Pair) :
    x ∈ gaps q r ↔ words q r (x.1++x.2) := by
  constructor
  · intro e
    obtain ⟨w,h,t⟩ := List.mem_flatMap.mp e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    simpa [tuples_mem,words,valid] using h
  · intro h
    obtain ⟨l,v⟩ := h
    refine List.mem_flatMap.mpr ⟨x.1++x.2,(tuples_mem _ _ _).mpr
      ⟨l,fun a m => List.mem_range.mpr (v a m)⟩,?_⟩
    simp at l
    exact List.mem_map.mpr ⟨x.1.length,List.mem_range.mpr (by omega),by simp⟩

theorem paddedRight (x a : W) :
    (∃ j r, x++Z j = a++r) ↔ a <+: (x++Z a.length) := by
  constructor
  · rintro ⟨j,r,h⟩
    have ha : a <+: (x++Z j) := ⟨r,h.symm⟩
    by_cases e : j≤a.length
    · apply ha.trans
      exact ⟨Z (a.length-j),by rw [List.append_assoc,zeros,Nat.add_sub_of_le e]⟩
    · rw [List.prefix_iff_eq_take] at ha ⊢
      rw [List.take_append,List.take_replicate,Nat.min_eq_left (by omega)] at ha
      rw [List.take_append,List.take_replicate,Nat.min_eq_left (by omega)]
      exact ha
  · rintro ⟨r,h⟩
    exact ⟨a.length,r,h.symm⟩

theorem paddedLeft (x a : W) :
    (∃ j r, Z j++x=r++a) ↔ a <:+ (Z a.length++x) := by
  constructor
  · rintro ⟨j,r,h⟩
    have v := (paddedRight x.reverse a.reverse).mp
      ⟨j,r.reverse,by simpa [Z] using congrArg List.reverse h⟩
    obtain ⟨s,e⟩ := v
    exact ⟨s.reverse,by simpa [Z] using congrArg List.reverse e⟩
  · rintro ⟨r,h⟩
    exact ⟨a.length,r,h.symm⟩

def matchesGap (x y : Pair) : Bool :=
  y.1.isSuffixOf (Z y.1.length++x.1) && y.2.isPrefixOf (x.2++Z y.2.length)
theorem matches_spec (x y : Pair) : matchesGap x y = true ↔ fits x y.1 y.2 := by
  simp only [matchesGap,Bool.and_eq_true,List.isSuffixOf_iff_suffix,
    List.isPrefixOf_iff_prefix,fits,paddedRight,paddedLeft]

def hasCover (q r h n : Nat) : Bool :=
  (tuples (gaps q (r+h-1)) n).any (fun L =>
    (gaps q r).all (fun y => L.any (fun x => matchesGap x y)))

theorem hasCover_spec (q r h n : Nat) :
    hasCover q r h n = true ↔ ∃ L, Cover q r h L ∧ L.length=n := by
  simp only [hasCover,List.any_eq_true,List.all_eq_true,matches_spec,tuples_mem,gaps_mem]
  constructor
  · rintro ⟨L,⟨e,a⟩,b⟩
    refine ⟨L,⟨?_,fun u v => b (u,v)⟩,e⟩
    intro x hx
    simpa [choice,words] using a x hx
  · rintro ⟨L,⟨a,b⟩,e⟩
    exact ⟨L,⟨e,by simpa [choice,words] using a⟩,fun y => b _ _⟩

-- Return an upper sentinel until the first success.
def firstSuccess (p : Nat → Bool) : Nat → Nat
  | 0 => if p 0 then 0 else 1
  | n+1 => let a := firstSuccess p n
           if a ≤ n then a else if p (n+1) then n+1 else n+2

theorem firstSuccess_spec (p : Nat → Bool) (n : Nat) :
    (∀ j, j ≤ n → p j = true → firstSuccess p n ≤ j) ∧
    (firstSuccess p n ≤ n → p (firstSuccess p n)=true) := by
  induction n with
  | zero => simp [firstSuccess];split <;> simp_all
  | succ n ih =>
    rw [firstSuccess]
    split
    · exact ⟨fun j le pj => by
        by_cases e : j≤n
        · exact ih.1 _ e pj
        · omega,fun _ => ih.2 (by omega)⟩
    · have a (j : Nat) (le : j ≤ n+1) (pj : p j=true) : j=n+1 := by
        by_cases e : j≤n
        · have := ih.1 _ e pj
          omega
        · omega
      split <;> grind

def tiles (q r h : Nat) := firstSuccess (hasCover q r h) (den q r)

theorem computed {q h : Nat} (r : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    Minimum q r h (tiles q r h) := by
  obtain ⟨T,⟨a,b⟩,e⟩ := minimum_exists q r h hq hh
  obtain ⟨c,d⟩ := firstSuccess_spec (hasCover q r h) (den q r)
  have u := c _ e ((hasCover_spec _ _ _ _).mpr a)
  exact ⟨(hasCover_spec _ _ _ _).mp (d (Nat.le_trans u e)),
    fun L v => Nat.le_trans u (b L v)⟩
end Line.Gap
#print axioms Line.Gap.computed

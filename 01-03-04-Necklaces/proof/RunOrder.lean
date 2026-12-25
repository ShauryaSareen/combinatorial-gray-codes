/-! Gray comparison of finite lists and run lists. Core Lean only, no project imports.
`RunBridge` transfers these results to `DD.LtG`, `DD.LeG` and `DD.Big`. -/
namespace Opus03.Order

/-! ## 1. Gray order on words -/

/-- Lexicographic Gray comparison; `p` is the parity of the prefix already read.
`.lt` means the first word occurs earlier in the binary reflected Gray code.
`.eq` means "equal, or one is a prefix of the other" (undecided). -/
def grayCmp : Bool → List Bool → List Bool → Ordering
  | p, a :: x, b :: y => if a = b then grayCmp (p ^^ a) x y else if a = p then .lt else .gt
  | _, _, _ => .eq

/-- Position in the binary reflected Gray code: binary value of the prefix parities. -/
def rankFrom : Bool → List Bool → Nat
  | _, [] => 0
  | p, a :: x => (p ^^ a).toNat * 2 ^ x.length + rankFrom (p ^^ a) x

def rank (x : List Bool) : Nat := rankFrom false x
def LtG (x y : List Bool) : Prop := grayCmp false x y = .lt
def LeG (x y : List Bool) : Prop := grayCmp false x y ≠ .gt

theorem rankFrom_lt (x : List Bool) : ∀ p, rankFrom p x < 2 ^ x.length := by
  induction x with
  | nil => intro p; simp [rankFrom]
  | cons a x ih =>
    intro p
    have h := ih (p ^^ a)
    simp only [rankFrom, List.length_cons, Nat.pow_succ]
    cases (p ^^ a) <;> simp_all <;> omega

/-- The comparison is exactly comparison of Gray ranks. -/
theorem grayCmp_eq_compare : ∀ (x y : List Bool) (p : Bool), x.length = y.length →
    grayCmp p x y = compare (rankFrom p x) (rankFrom p y)
  | [], [], _, _ => by simp [grayCmp, rankFrom]
  | a :: x, b :: y, p, h => by
    have hl : x.length = y.length := by simpa using h
    have ih := grayCmp_eq_compare x y (p ^^ a) hl
    have h1 := rankFrom_lt x (p ^^ a)
    have h2 := rankFrom_lt y (p ^^ b)
    simp only [grayCmp, rankFrom, hl] at *
    split
    · next hab =>
      subst hab; rw [ih]
      simp only [Nat.compare_eq_ite_lt]
      repeat' split
      all_goals first | rfl | omega
    · next hab =>
      cases p <;> cases a <;> cases b <;> first
        | exact absurd rfl hab
        | (simp at h1 h2 ⊢
           first
           | exact (Nat.compare_eq_lt.2 (by omega)).symm
           | exact (Nat.compare_eq_gt.2 (by omega)).symm
           | exact Nat.compare_eq_lt.2 (by omega)
           | exact Nat.compare_eq_gt.2 (by omega)
           | omega)

theorem ltG_iff {x y : List Bool} (h : x.length = y.length) : LtG x y ↔ rank x < rank y := by
  unfold LtG rank; rw [grayCmp_eq_compare x y _ h]; simp [Nat.compare_eq_lt]

theorem leG_iff {x y : List Bool} (h : x.length = y.length) : LeG x y ↔ rank x ≤ rank y := by
  unfold LeG rank; rw [grayCmp_eq_compare x y _ h]; simp [Nat.compare_eq_gt]

/-- Equal-length words tie only when they are the same word. -/
theorem grayCmp_eq_iff : ∀ (x y : List Bool) (p : Bool), x.length = y.length →
    (grayCmp p x y = .eq ↔ x = y)
  | [], [], _, _ => by simp [grayCmp]
  | a :: x, b :: y, p, h => by
    have ih := grayCmp_eq_iff x y (p ^^ a) (by simpa using h)
    simp only [grayCmp]
    split
    · next e => subst e; simp [ih]
    · next e => split <;> simp [e]

theorem grayCmp_swap {x y : List Bool} (h : x.length = y.length) :
    grayCmp false y x = (grayCmp false x y).swap := by
  rw [grayCmp_eq_compare y x _ h.symm, grayCmp_eq_compare x y _ h, Nat.compare_swap]

theorem rank_inj {x y : List Bool} (h : x.length = y.length) (e : rank x = rank y) : x = y := by
  apply (grayCmp_eq_iff x y false h).1
  rw [grayCmp_eq_compare x y _ h]; simpa [rank] using e

/-- A decided comparison of prefixes is never changed by what follows. -/
theorem grayCmp_append : ∀ (x y s t : List Bool) (p : Bool), grayCmp p x y ≠ .eq →
    grayCmp p (x ++ s) (y ++ t) = grayCmp p x y
  | [], _, _, _, _, h => by simp [grayCmp] at h
  | _ :: _, [], _, _, _, h => by simp [grayCmp] at h
  | a :: x, b :: y, s, t, p, h => by
    simp only [List.cons_append, grayCmp] at *
    split
    · next e => simp only [e, if_true] at h; exact grayCmp_append x y s t _ (by simpa [e] using h)
    · rfl

/-! ## 2. Run lengths -/

/-- Word with alternating runs of the given lengths, the first run consisting of `b`. -/
def runWord : Bool → List Nat → List Bool
  | _, [] => []
  | b, k :: ks => List.replicate k b ++ runWord (!b) ks

/-- Symbolic comparator.  `p` = parity so far, `b` = letter of the current run.
When runs differ, the shorter one decides; if the shorter one is the last run listed,
nothing is decided (its word is a prefix of the other). -/
def runCmp : Bool → Bool → List Nat → List Nat → Ordering
  | p, b, k :: ks, l :: ls =>
    if k = l then runCmp (p ^^ (b && k % 2 == 1)) (!b) ks ls
    else if k < l then
      if ks = [] then .eq else if (p ^^ (b && k % 2 == 1)) = !b then .lt else .gt
    else
      if ls = [] then .eq else if (p ^^ (b && l % 2 == 1)) = b then .lt else .gt
  | _, _, _, _ => .eq

/-- The same comparator without the "last run" guard. -/
def runCmpNaive : Bool → Bool → List Nat → List Nat → Ordering
  | p, b, k :: ks, l :: ls =>
    if k = l then runCmpNaive (p ^^ (b && k % 2 == 1)) (!b) ks ls
    else if k < l then
      if (p ^^ (b && k % 2 == 1)) = !b then .lt else .gt
    else
      if (p ^^ (b && l % 2 == 1)) = b then .lt else .gt
  | _, _, _, _ => .eq

def Pos (ks : List Nat) : Prop := ∀ k ∈ ks, 0 < k

theorem grayCmp_replicate (b : Bool) (x y : List Bool) : ∀ (k : Nat) (p : Bool),
    grayCmp p (List.replicate k b ++ x) (List.replicate k b ++ y)
      = grayCmp (p ^^ (b && k % 2 == 1)) x y := by
  intro k
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    simp only [List.replicate_succ, List.cons_append, grayCmp, if_true]
    rw [ih]; congr 1
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      cases p <;> cases b <;> simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      cases p <;> cases b <;> simp [h, this]

theorem runWord_head {b : Bool} {k : Nat} {ks : List Nat} (h : 0 < k) :
    runWord b (k :: ks) = b :: (List.replicate (k - 1) b ++ runWord (!b) ks) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [runWord, List.replicate_succ]

/-- **Comparator bridge.**  For positive run lengths, the symbolic comparator equals the
Gray comparison of the words.  No equal-length hypothesis: truncation is covered. -/
theorem runCmp_correct : ∀ (ks ls : List Nat) (p b : Bool), Pos ks → Pos ls →
    runCmp p b ks ls = grayCmp p (runWord b ks) (runWord b ls)
  | [], _, _, _, _, _ => by simp [runCmp, runWord, grayCmp]
  | _ :: _, [], _, _, _, _ => by simp [runCmp, runWord, grayCmp]
  | k :: ks, l :: ls, p, b, hk, hl => by
    have hks : Pos ks := fun a h => hk a (List.mem_cons_of_mem _ h)
    have hls : Pos ls := fun a h => hl a (List.mem_cons_of_mem _ h)
    simp only [runCmp]
    split
    · next e =>
      subst e
      rw [runCmp_correct ks ls _ _ hks hls]
      simp only [runWord]; rw [grayCmp_replicate]
    · next ne =>
      split
      · next lt =>
        have e2 : runWord b (l :: ls)
            = List.replicate k b ++ (runWord b ((l - k) :: ls)) := by
          simp only [runWord, ← List.append_assoc, List.replicate_append_replicate]
          congr 2; omega
        rw [e2, runWord_head (k := l - k) (by omega), runWord, grayCmp_replicate]
        cases ks with
        | nil => simp [runWord, grayCmp]
        | cons c ks =>
          rw [runWord_head (hks c (by simp))]
          generalize (p ^^ (b && k % 2 == 1)) = q
          cases b <;> cases q <;> simp [grayCmp]
      · next nlt =>
        have e2 : runWord b (k :: ks)
            = List.replicate l b ++ (runWord b ((k - l) :: ks)) := by
          simp only [runWord, ← List.append_assoc, List.replicate_append_replicate]
          congr 2; omega
        rw [e2, runWord_head (k := k - l) (by omega), runWord, grayCmp_replicate]
        cases ls with
        | nil => simp [runWord, grayCmp]
        | cons c ls =>
          rw [runWord_head (hls c (by simp))]
          generalize (p ^^ (b && l % 2 == 1)) = q
          cases b <;> cases q <;> simp [grayCmp]

theorem runWord_length (ks : List Nat) : ∀ b, (runWord b ks).length = ks.sum := by
  induction ks with
  | nil => intro b; rfl
  | cons k ks ih => intro b; simp [runWord, ih]

/-- With equal total length the unguarded comparator is also correct. -/
theorem naive_correct : ∀ (ks ls : List Nat) (p b : Bool), Pos ks → Pos ls →
    ks.sum = ls.sum → runCmpNaive p b ks ls = runCmp p b ks ls
  | [], _, _, _, _, _, _ => by simp [runCmp, runCmpNaive]
  | _ :: _, [], _, _, _, _, _ => by simp [runCmp, runCmpNaive]
  | k :: ks, l :: ls, p, b, hk, hl, hs => by
    simp only [List.sum_cons] at hs
    simp only [runCmp, runCmpNaive]
    split
    · exact naive_correct ks ls _ _ (fun a h => hk a (List.mem_cons_of_mem _ h))
        (fun a h => hl a (List.mem_cons_of_mem _ h)) (by omega)
    · split
      · have : ks ≠ [] := by rintro rfl; simp at hs; omega
        simp [this]
      · have : ls ≠ [] := by rintro rfl; simp at hs; omega
        simp [this]

/-- Smallest failure of the unguarded comparator on truncated data: `0` against `00`. -/
theorem naive_fails_on_truncation :
    runCmpNaive false false [1] [2] = .gt ∧
    grayCmp false (runWord false [1]) (runWord false [2]) = .eq ∧
    grayCmp false (runWord false [1] ++ [false, false]) (runWord false [2] ++ [true]) = .lt := by
  decide

/-! ## 3. Rotations -/

def IsRot (x y : List Bool) : Prop := ∃ u v, x = u ++ v ∧ y = v ++ u

theorem IsRot.refl (x : List Bool) : IsRot x x := ⟨[], x, by simp, by simp⟩
theorem IsRot.symm {x y : List Bool} : IsRot x y → IsRot y x
  | ⟨u, v, h1, h2⟩ => ⟨v, u, h2, h1⟩
theorem IsRot.length_eq {x y : List Bool} : IsRot x y → x.length = y.length
  | ⟨u, v, h1, h2⟩ => by subst h1 h2; simp; omega
theorem IsRot.trans {x y z : List Bool} : IsRot x y → IsRot y z → IsRot x z := by
  rintro ⟨u, v, rfl, rfl⟩ ⟨s, t, h, rfl⟩
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · exact ⟨a, t ++ v, by simp, by simp⟩
  · exact ⟨u ++ s, a, by simp, by simp⟩

/-- Canonical: first in Gray order among all rotations (ties allowed). -/
def Canon (w : List Bool) : Prop := ∀ r, IsRot w r → LeG w r

instance rotSetoid : Setoid (List Bool) := ⟨IsRot, IsRot.refl, IsRot.symm, IsRot.trans⟩
/-- Necklaces: the rotation quotient. -/
abbrev Necklace := Quotient rotSetoid

theorem canon_unique {x y : List Bool} (hx : Canon x) (hy : Canon y) (h : IsRot x y) : x = y := by
  have l := h.length_eq
  exact rank_inj l (Nat.le_antisymm ((leG_iff l).1 (hx y h)) ((leG_iff l.symm).1 (hy x h.symm)))

theorem exists_canon (x : List Bool) : ∃ w, IsRot x w ∧ Canon w := by
  have key : ∀ N x, rank x ≤ N → ∃ w, IsRot x w ∧ Canon w := by
    intro N
    induction N with
    | zero =>
      intro x hx
      exact ⟨x, .refl x, fun r hr => (leG_iff hr.length_eq).2 (by omega)⟩
    | succ N ih =>
      intro x hx
      by_cases h : ∃ r, IsRot x r ∧ rank r < rank x
      · obtain ⟨r, h1, h2⟩ := h
        obtain ⟨w, h3, h4⟩ := ih r (by omega)
        exact ⟨w, h1.trans h3, h4⟩
      · exact ⟨x, .refl x, fun r hr => (leG_iff hr.length_eq).2
          (Nat.le_of_not_lt fun hlt => h ⟨r, hr, hlt⟩)⟩
  exact key _ x (Nat.le_refl _)

/-- Distinct canonical words are distinct necklaces, and conversely. -/
theorem necklace_eq_iff {x y : List Bool} (hx : Canon x) (hy : Canon y) :
    (Quotient.mk rotSetoid x = Quotient.mk rotSetoid y) ↔ x = y :=
  ⟨fun h => canon_unique hx hy (Quotient.exact h), fun h => by rw [h]⟩

/-! ## 4. Pair rotations suffice -/

/-- `(z,o)` stands for `0^z 1^o`. -/
def pairRuns : List (Nat × Nat) → List Nat
  | [] => []
  | q :: P => q.1 :: q.2 :: pairRuns P

def pairWord (P : List (Nat × Nat)) : List Bool := runWord false (pairRuns P)
def PosP (P : List (Nat × Nat)) : Prop := ∀ q ∈ P, 0 < q.1 ∧ 0 < q.2
def pairCmp (P Q : List (Nat × Nat)) : Ordering := runCmp false false (pairRuns P) (pairRuns Q)

theorem pairWord_cons (q : Nat × Nat) (P) : pairWord (q :: P)
    = List.replicate q.1 false ++ (List.replicate q.2 true ++ pairWord P) := rfl

theorem pairWord_append (P Q) : pairWord (P ++ Q) = pairWord P ++ pairWord Q := by
  induction P with
  | nil => rfl
  | cons q P ih => simp [pairWord_cons, ih]

theorem PosP.runs {P} (h : PosP P) : Pos (pairRuns P) := by
  induction P with
  | nil => intro k hk; simp [pairRuns] at hk
  | cons q P ih =>
    intro k hk
    simp only [pairRuns, List.mem_cons] at hk
    have hq := h q (by simp)
    rcases hk with rfl | rfl | hk
    · exact hq.1
    · exact hq.2
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) k hk

theorem PosP.rot {A B} (h : PosP (A ++ B)) : PosP (B ++ A) := fun q hq => h q (by
  simp only [List.mem_append] at *; exact hq.symm)

/-- The pair comparator is the strict/weak Gray comparison of the two words. -/
theorem pairCmp_correct {P Q} (hP : PosP P) (hQ : PosP Q) :
    pairCmp P Q = grayCmp false (pairWord P) (pairWord Q) :=
  runCmp_correct _ _ _ _ hP.runs hQ.runs

/-- Cutting a pair word anywhere: the tail is empty, or starts with `1`, or starts
inside (or at the start of) a zero run. -/
theorem cut_cases : ∀ (P : List (Nat × Nat)) (u v : List Bool), pairWord P = u ++ v →
    v = [] ∨ (∃ t, v = true :: t) ∨
    ∃ A q B i j, P = A ++ q :: B ∧ q.1 = i + (j + 1) ∧
      u = pairWord A ++ List.replicate i false ∧
      v = List.replicate (j + 1) false ++ (List.replicate q.2 true ++ pairWord B)
  | [], u, v, h => by
    left; have : u ++ v = [] := h.symm
    exact (List.append_eq_nil_iff.1 this).2
  | q :: P, u, v, h => by
    rw [pairWord_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a, rfl, h2⟩ | ⟨a, h1, h2⟩
    · rcases List.append_eq_append_iff.1 h2 with ⟨c, rfl, h3⟩ | ⟨c, h3, h4⟩
      · rcases cut_cases P c v h3 with h | h | ⟨A, r, B, i, j, rfl, e, rfl, rfl⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨q :: A, r, B, i, j, rfl, e, by simp [pairWord_cons], rfl⟩)
      · cases c with
        | nil =>
          rcases cut_cases P [] v (by simpa using h4.symm) with h | h | ⟨A, r, B, i, j, rfl, e, hu, rfl⟩
          · exact .inl h
          · exact .inr (.inl h)
          · refine .inr (.inr ⟨q :: A, r, B, i, j, rfl, e, ?_, rfl⟩)
            have ha : a = List.replicate q.2 true := by simpa using h3.symm
            simp only [pairWord_cons, List.append_assoc, ← hu]; simp [ha]
        | cons d c =>
          have : d ∈ List.replicate q.2 true := by rw [h3]; simp
          have := List.eq_of_mem_replicate this
          subst this; exact .inr (.inl ⟨_, h4⟩)
    · cases a with
      | nil =>
        by_cases hq : q.2 = 0
        · rcases cut_cases P [] v (by simpa [hq] using h2.symm) with h | h | ⟨A, r, B, i, j, rfl, e, hu, rfl⟩
          · exact .inl h
          · exact .inr (.inl h)
          · refine .inr (.inr ⟨q :: A, r, B, i, j, rfl, e, ?_, rfl⟩)
            have hu' : u = List.replicate q.1 false := by simpa using h1.symm
            simp only [pairWord_cons, List.append_assoc, ← hu]; simp [hu', hq]
        · obtain ⟨m, hm⟩ : ∃ m, q.2 = m + 1 := ⟨q.2 - 1, by omega⟩
          refine .inr (.inl ⟨List.replicate m true ++ pairWord P, ?_⟩)
          simpa [hm, List.replicate_succ] using h2
      | cons d a =>
        have hh := List.append_eq_replicate_iff.1 h1.symm
        refine .inr (.inr ⟨[], q, P, u.length, a.length, rfl, ?_, ?_, ?_⟩)
        · have := hh.1; simpa using this.symm
        · have := hh.2.1; simpa [pairWord, pairRuns, runWord] using this
        · rw [h2]; congr 1; simpa using hh.2.2

/-- **Canonicality bridge.**  Among all rotations it suffices to test those that start at
the beginning of a zero run. -/
theorem canon_iff_pairs {P : List (Nat × Nat)} (hP : PosP P) :
    Canon (pairWord P) ↔ ∀ A B, P = A ++ B → pairCmp P (B ++ A) ≠ .gt := by
  constructor
  · rintro h A B rfl
    rw [pairCmp_correct hP hP.rot]
    exact h _ ⟨pairWord A, pairWord B, pairWord_append A B, pairWord_append B A⟩
  · rintro h r ⟨u, v, h1, rfl⟩
    have hself : LeG (pairWord P) (pairWord P) := (leG_iff rfl).2 (Nat.le_refl _)
    rcases cut_cases P u v h1 with rfl | ⟨t, rfl⟩ | ⟨A, q, B, i, j, rfl, e, rfl, rfl⟩
    · simp only [List.append_nil] at h1; subst h1; simpa using hself
    · -- the rotation starts with 1, the word with 0
      cases P with
      | nil => simp [pairWord, pairRuns, runWord] at h1
      | cons q P =>
        obtain ⟨m, hm⟩ : ∃ m, q.1 = m + 1 := ⟨q.1 - 1, by have := (hP q (by simp)).1; omega⟩
        simp [LeG, pairWord_cons, hm, List.replicate_succ, grayCmp]
    · have hs := h A (q :: B) rfl
      rw [pairCmp_correct hP hP.rot] at hs
      have hq := (hP q (by simp))
      cases i with
      | zero => simpa [pairWord_append, pairWord_cons, e, LeG] using hs
      | succ i =>
        -- a start inside the zero run loses to the start of that run
        have l1 : (pairWord (A ++ q :: B)).length = (pairWord (q :: B ++ A)).length :=
          IsRot.length_eq ⟨_, _, pairWord_append A (q :: B), pairWord_append (q :: B) A⟩
        have l2 : (pairWord (A ++ q :: B)).length = ((List.replicate (j + 1) false ++
            (List.replicate q.2 true ++ pairWord B)) ++
            (pairWord A ++ List.replicate (i + 1) false)).length := by
          rw [h1]; simp; omega
        have h3 : LtG (pairWord (q :: B ++ A)) ((List.replicate (j + 1) false ++
            (List.replicate q.2 true ++ pairWord B)) ++
            (pairWord A ++ List.replicate (i + 1) false)) := by
          obtain ⟨m, hm⟩ : ∃ m, q.2 = m + 1 := ⟨q.2 - 1, by omega⟩
          have e3 : List.replicate q.1 false
              = List.replicate (j + 1) false ++ false :: List.replicate i false := by
            rw [← List.replicate_succ, List.replicate_append_replicate]; congr 1; omega
          rw [List.cons_append, pairWord_cons, e3]
          simp only [LtG, List.append_assoc]
          rw [grayCmp_replicate]
          simp [hm, List.replicate_succ, grayCmp]
        have h4 := (leG_iff l1).1 hs
        have h5 := (ltG_iff (l1.symm.trans l2)).1 h3
        exact (leG_iff l2).2 (by omega)

/-- Refinement: only zero runs as long as the first one need a full comparison. -/
theorem canon_iff_max {z o : Nat} {P : List (Nat × Nat)} (hP : PosP ((z, o) :: P)) :
    Canon (pairWord ((z, o) :: P)) ↔ (∀ q ∈ P, q.1 ≤ z) ∧
      ∀ A o' B, P = A ++ (z, o') :: B →
        pairCmp ((z, o) :: P) ((z, o') :: B ++ (z, o) :: A) ≠ .gt := by
  rw [canon_iff_pairs hP]
  constructor
  · intro h
    refine ⟨fun q hq => ?_, fun A o' B e => ?_⟩
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
      have := h ((z, o) :: A) (q :: B) rfl
      apply Nat.le_of_not_lt; intro hlt; apply this
      have : z ≠ q.1 := by omega
      simp [pairCmp, pairRuns, runCmp, this, hlt]
    · exact h ((z, o) :: A) ((z, o') :: B) (by simp [e])
  · rintro ⟨h1, h2⟩ A B e
    have refl' : pairCmp ((z, o) :: P) ((z, o) :: P) ≠ .gt := by
      rw [pairCmp_correct hP hP]; exact (leG_iff rfl).2 (Nat.le_refl _)
    cases A with
    | nil => simp only [List.nil_append] at e; subst e; simpa using refl'
    | cons a A =>
      cases B with
      | nil => simp only [List.append_nil] at e; rw [← e]; simpa using refl'
      | cons q B =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨z', o'⟩ := q
        by_cases hz : z = z'
        · subst hz; exact h2 A o' B rfl
        · have := h1 (z', o') (by simp)
          have n1 : ¬ z < z' := by simp at this; omega
          simp [pairCmp, pairRuns, runCmp, hz, n1]

/-- **Periodic ties.**  A rotation start ties with the word exactly when the rotated word
is the same word; `≠ .gt` therefore accepts ties, and `= .lt` would reject every
periodic necklace. -/
theorem tie_iff {A B : List (Nat × Nat)} (h : PosP (A ++ B)) :
    pairCmp (A ++ B) (B ++ A) = .eq ↔ pairWord (A ++ B) = pairWord (B ++ A) := by
  rw [pairCmp_correct h h.rot]
  exact grayCmp_eq_iff _ _ _ (by simp [pairWord_append]; omega)

/-- `0101` is canonical although a proper rotation start ties with it. -/
theorem periodic_example : Canon (pairWord [(1, 1), (1, 1)]) ∧
    pairCmp [(1, 1), (1, 1)] ([(1, 1)] ++ [(1, 1)]) = .eq := by
  refine ⟨(canon_iff_max (by simp [PosP])).2 ⟨by simp, ?_⟩, by decide⟩
  rintro A o' B e
  cases A with
  | nil => simp at e; obtain ⟨rfl, rfl⟩ := e; decide
  | cons a A => simp at e

/-! ## 5. Tagged representatives: `u1` against `1u` -/

theorem grayCmp_not : ∀ (x y : List Bool) (p : Bool),
    grayCmp (!p) x y = (grayCmp p x y).swap
  | [], _, _ => by simp [grayCmp]
  | _ :: _, [], _ => by simp [grayCmp]
  | a :: x, b :: y, p => by
    have ih := grayCmp_not x y (p ^^ a)
    simp only [grayCmp]
    split
    · next e => rw [← ih]; congr 1; cases p <;> cases a <;> rfl
    · next e => cases p <;> cases a <;> simp

/-- A tag `1` in FRONT reverses the Gray order of the remaining letters. -/
theorem front_tag_reverses (u v : List Bool) :
    grayCmp false (true :: u) (true :: v) = (grayCmp false u v).swap := by
  rw [← grayCmp_not]; simp [grayCmp]

/-- A tag `1` at the END keeps it. -/
theorem end_tag_preserves {u v : List Bool} (h : u.length = v.length) :
    grayCmp false (u ++ [true]) (v ++ [true]) = grayCmp false u v := by
  by_cases e : grayCmp false u v = .eq
  · rw [e]; have := (grayCmp_eq_iff u v false h).1 e; subst this
    exact (grayCmp_eq_iff _ _ _ rfl).2 rfl
  · exact grayCmp_append u v _ _ _ e

/-- **Direction theorem.**  `1u` before `1v` in Gray order iff `v1` before `u1`. -/
theorem direction {u v : List Bool} (h : u.length = v.length) :
    LtG (true :: u) (true :: v) ↔ LtG (v ++ [true]) (u ++ [true]) := by
  unfold LtG
  rw [front_tag_reverses, end_tag_preserves h.symm,
    show grayCmp false v u = (grayCmp false u v).swap from ?_]
  rw [grayCmp_eq_compare v u _ h.symm, grayCmp_eq_compare u v _ h, Nat.compare_swap]

/-- Among rotations, Gray-last with the tag in front = Gray-first with the tag at the end. -/
theorem canon_iff_front_max (u : List Bool) :
    Canon (u ++ [true]) ↔ ∀ r, IsRot (true :: u) r → LeG r (true :: u) := by
  have tag : IsRot (true :: u) (u ++ [true]) := ⟨[true], u, rfl, rfl⟩
  constructor
  · intro h r hr
    cases r with
    | nil => simp [LeG, grayCmp]
    | cons a v =>
      cases a with
      | false => simp [LeG, grayCmp]
      | true =>
        have l : u.length = v.length := by simpa using hr.length_eq
        have := h _ (tag.symm.trans (hr.trans ⟨[true], v, rfl, rfl⟩))
        intro hc; apply this
        rw [end_tag_preserves l]
        rw [front_tag_reverses, grayCmp_eq_compare v u _ l.symm, Nat.compare_swap] at hc
        rw [grayCmp_eq_compare u v _ l]; exact hc
  · intro h r hr
    -- compare with the true minimum of the class, which must end in 1
    obtain ⟨m, hm, hc⟩ := exists_canon (u ++ [true])
    have key : ∃ v, m = v ++ [true] := by
      rcases List.eq_nil_or_concat m with rfl | ⟨s, b, rfl⟩
      · have := hm.length_eq; simp at this
      · cases b with
        | true => exact ⟨s, by simp⟩
        | false =>
          exfalso
          have ht : true ∈ s := by
            obtain ⟨a, b, e1, e2⟩ := hm
            have : true ∈ a ++ b := by rw [← e1]; simp
            have : true ∈ b ++ a := by simp only [List.mem_append] at *; exact this.symm
            rw [← e2] at this; simpa using this
          have hlt : ∀ s : List Bool, true ∈ s → ∀ t, grayCmp false (s ++ t) (false :: s) = .gt := by
            intro s
            induction s with
            | nil => simp
            | cons a s ih =>
              intro ht t
              cases a with
              | true => simp [grayCmp]
              | false => simpa [grayCmp] using ih (by simpa using ht) t
          exact hc (false :: s) ⟨s, [false], by simp, rfl⟩ (by simpa using hlt s ht [false])
    obtain ⟨v, rfl⟩ := key
    have l : u.length = v.length := by simpa using hm.length_eq
    have h1 := h (true :: v) ((tag.trans hm).trans ⟨v, [true], rfl, rfl⟩)
    have h2 : LeG (u ++ [true]) (v ++ [true]) := by
      unfold LeG at *
      rw [end_tag_preserves l]
      rw [front_tag_reverses, grayCmp_eq_compare v u _ l.symm, Nat.compare_swap] at h1
      rw [grayCmp_eq_compare u v _ l]; exact h1
    have h3 := (leG_iff hm.length_eq).1 h2
    have h4 := (leG_iff (hm.symm.trans hr).length_eq).1 (hc r (hm.symm.trans hr))
    exact (leG_iff hr.length_eq).2 (Nat.le_trans h3 h4)

abbrev w10000 : List Bool := [true, false, false, false, false]
abbrev w10010 : List Bool := [true, false, false, true, false]

/-- `10010` precedes `10000` as a word (ranks 28, 31), but the necklace of `10000`
precedes that of `10010` (representatives `00001`, `00101`, ranks 1, 6). -/
theorem example_10000_10010 :
    rank w10010 = 28 ∧ rank w10000 = 31 ∧ LtG w10010 w10000 ∧
    IsRot w10000 (pairWord [(4, 1)]) ∧ IsRot w10010 (pairWord [(2, 1), (1, 1)]) ∧
    rank (pairWord [(4, 1)]) = 1 ∧ rank (pairWord [(2, 1), (1, 1)]) = 6 ∧
    LtG (pairWord [(4, 1)]) (pairWord [(2, 1), (1, 1)]) := by
  refine ⟨by decide, by decide, by unfold LtG; decide, ⟨[true], [false, false, false, false], by decide, by decide⟩,
    ⟨[true], [false, false, true, false], by decide, by decide⟩, by decide, by decide, by unfold LtG; decide⟩

theorem example_canon : Canon (pairWord [(4, 1)]) ∧ Canon (pairWord [(2, 1), (1, 1)]) := by
  constructor
  · exact (canon_iff_max (by simp [PosP])).2 ⟨by simp, by simp⟩
  · refine (canon_iff_max (by simp [PosP])).2 ⟨by simp, ?_⟩
    rintro A o' B e
    have : (2, o') ∈ [(1, 1)] := by rw [e]; simp
    simp at this

/-- Smallest counterexample to "word order = necklace order" at equal length: `11`, `10`. -/
theorem smallest_order_mismatch :
    LtG [true, true] [true, false] ∧ LtG [false, true] [true, true] ∧
    IsRot [true, false] [false, true] ∧
    (∀ a b : Bool, LtG [a] [b] → ∀ x y, IsRot [a] x → IsRot [b] y → LtG x y) := by
  refine ⟨by unfold LtG; decide, by unfold LtG; decide, ⟨[true], [false], rfl, rfl⟩, ?_⟩
  have one : ∀ (a : Bool) x, IsRot [a] x → x = [a] := by
    rintro a x ⟨u, v, e, rfl⟩
    cases u with
    | nil => simpa using e.symm
    | cons c u => simp at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  intro a b h x y hx hy; rw [one a x hx, one b y hy]; exact h

end Opus03.Order

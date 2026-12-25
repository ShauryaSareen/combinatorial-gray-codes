import Forward
/-! Decomposed certificate checking. Every test is stated per index, `∀ i < N, f i = true`,
and proved in chunks `allRange f a b = true`, each a separate declaration, so the kernel's
reduction cache stays bounded. -/
namespace Chunk
open DD Check Flux Forward

def allRange (f : Nat → Bool) (a : Nat) : Nat → Bool
| 0 => true
| k+1 => f a && allRange f (a+1) k

theorem allRange_sound {f : Nat → Bool} {a k : Nat} (h : allRange f a k = true) :
    ∀ i, a ≤ i → i < a+k → f i = true := by
  induction k generalizing a with
  | zero => intro i u v; omega
  | succ k ih =>
    rw [allRange,Bool.and_eq_true] at h
    intro i u v
    by_cases e : i = a
    · subst e; exact h.1
    exact ih h.2 i (by omega) (by omega)

/-- Glue: chunks given as a list of (start,length) covering [0,N) contiguously. -/
def Covers (f : Nat → Bool) : Nat → List (Nat × Nat) → Prop
| N, [] => N = 0
| N, (a,k)::rest => a + k = N ∧ allRange f a k = true ∧ Covers f a rest

theorem covers_sound {f : Nat → Bool} : ∀ {N : Nat} {cs : List (Nat × Nat)},
    Covers f N cs → ∀ i, i < N → f i = true
| N, [], h => by intro i v; simp [Covers] at h; omega
| N, (a,k)::rest, h => by
    obtain ⟨e,c,r⟩ := h
    intro i v
    by_cases w : i < a
    · exact covers_sound r i w
    exact allRange_sound c i (by omega) (by omega)

/-- Per-index tests. -/
def nodupAt (l : List Nat) (i : Nat) : Bool := !((l.drop (i+1)).contains (l.getD i 0))
def permAt (l m : List Nat) (i : Nat) : Bool :=
  let x := (l++m).getD i 0
  l.count x == m.count x
def validAt (hn : 0<n) (r : Nat) (l : List Nat) (i : Nat) : Bool := valid hn r (l.getD i 0)
def edgeAt (hn : 0<n) (T : List (Arc Nat)) (i : Nat) : Bool := edgeOK hn (T.getD i (0,0))
def fwdAt (T : List (Arc Nat)) (L ps : List Nat) (i : Nat) : Bool :=
  i == 0 || (let j := ps.getD i 0
    decide (j < i) && (T.contains (L.getD i 0, L.getD j 0) || T.contains (L.getD j 0, L.getD i 0)))
def coverAt (n r m : Nat) (i : Nat) : Bool :=
  let k := weight (bits n i)
  k < r || n-r < k || m.testBit i
def maskOK (hn : 0<n) (S : List Nat) (m : Nat) : Bool :=
  mask (S.flatMap fun x => (List.range n).map (fun i => enc hn (rot hn (bits n x) i))) == m

theorem getD_mem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]

theorem nodup_of {l : List Nat} (h : ∀ i, i < l.length → nodupAt l i = true) : l.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij e
  have w := h i hi
  simp only [nodupAt,Bool.not_eq_true'] at w
  have mem : l[j] ∈ l.drop (i+1) := by
    rw [List.mem_iff_getElem]
    exact ⟨j-(i+1),by simp; omega,by simp [show i+1+(j-(i+1))=j by omega]⟩
  rw [getD_mem hi,e] at w
  have := List.contains_iff_mem.mpr mem
  rw [w] at this
  contradiction

theorem perm_of {l m : List Nat} (h : ∀ i, i < (l++m).length → permAt l m i = true) : l.Perm m := by
  rw [List.perm_iff_count]
  intro x
  by_cases t : x ∈ l++m
  · obtain ⟨i,hi,e⟩ := List.getElem_of_mem t
    have w := h i hi
    simp only [permAt,beq_iff_eq] at w
    rwa [getD_mem hi,e] at w
  · simp only [List.mem_append,not_or] at t
    rw [List.count_eq_zero_of_not_mem t.1,List.count_eq_zero_of_not_mem t.2]

theorem all_of {p : Nat → Bool} {l : List Nat} (h : ∀ i, i < l.length → p (l.getD i 0) = true) :
    l.all p = true := by
  apply List.all_eq_true.mpr
  intro x m
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
  have w := h i hi
  rwa [getD_mem hi] at w

theorem allArc_of {p : Arc Nat → Bool} {l : List (Arc Nat)}
    (h : ∀ i, i < l.length → p (l.getD i (0,0)) = true) : l.all p = true := by
  apply List.all_eq_true.mpr
  intro x m
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
  have w := h i hi
  rwa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at w

theorem fwd_of {T : List (Arc Nat)} {L ps : List Nat}
    (h : ∀ i, i < L.length → fwdAt T L ps i = true) : fwdOk T L ps = true := by
  apply List.all_eq_true.mpr
  intro i m
  exact h i (List.mem_range.mp m)

theorem cover_of {n r m : Nat} {hn : 0<n} {S : List Nat} (a : maskOK hn S m = true)
    (b : ∀ i, i < 2^n → coverAt n r m i = true) : cover hn r S m = true := by
  unfold cover
  rw [Bool.and_eq_true]
  refine ⟨a,List.all_eq_true.mpr fun i t => b i (List.mem_range.mp t)⟩

/-- Certificate theorem from decomposed checks. -/
theorem certifyChunks {n r : Nat} {hn : 0<n} {A B L ps : List Nat} {R T : List (Arc Nat)} {m : Nat}
    (sz : 3≤(A++B).length)
    (nd : ∀ i, i < (A++B).length → nodupAt (A++B) i = true)
    (v : ∀ i, i < (A++B).length → validAt hn r (A++B) i = true)
    (mk : maskOK hn (A++B) m = true) (cv : ∀ i, i < 2^n → coverAt n r m i = true)
    (board : Board R T)
    (l : ∀ i, i < (R.map Prod.fst ++ (A++A)).length → permAt (R.map Prod.fst) (A++A) i = true)
    (j : ∀ i, i < (R.map Prod.snd ++ (B++B)).length → permAt (R.map Prod.snd) (B++B) i = true)
    (order : ∀ i, i < (L ++ (A++B)).length → permAt L (A++B) i = true)
    (g : ∀ i, i < L.length → fwdAt T L ps i = true)
    (e : ∀ i, i < T.length → edgeAt hn T i = true) : BandCycle hn r :=
  certifyFwd sz (nodup_of nd) (all_of v) (cover_of mk cv) board (perm_of l) (perm_of j)
    (perm_of order) (fwd_of g) (allArc_of e)
end Chunk

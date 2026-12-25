import Lift
/-! Run-length words (Stage 10, bridge item 1, legality half).

A cyclic binary word is given by a list of pairs (o, z): o ones followed by z zeros.
Zero-length runs are allowed, so merging of runs needs no normalisation.
Main results:
* `runs_length`, `runs_count`: length and weight;
* `rotPairs`: moving the first pair to the end is a rotation (`DD.rot`) of the word;
* `split_edge`: splitting a zeros run z = j+1+k into (j zeros, one 1, k zeros) flips exactly one bit;
* `split_adj`: hence the two words are adjacent in the rotation quotient (`DD.OrbAdj`),
  also after any number of pair rotations of the result. -/
namespace RunWords
open DD

def block (p : Nat × Nat) : List Bool := List.replicate p.1 true ++ List.replicate p.2 false
def word (L : List (Nat × Nat)) : List Bool := L.flatMap block
def size (L : List (Nat × Nat)) : Nat := (L.map fun p => p.1 + p.2).sum
def ones (L : List (Nat × Nat)) : Nat := (L.map Prod.fst).sum

theorem word_append (a b : List (Nat × Nat)) : word (a ++ b) = word a ++ word b := by
  simp [word,List.flatMap_append]

theorem runs_length (L : List (Nat × Nat)) : (word L).length = size L := by
  induction L with
  | nil => simp [word,size]
  | cons p L ih =>
    simp only [word,List.flatMap_cons,List.length_append] at ih ⊢
    rw [ih]; simp [block,size]

theorem runs_count (L : List (Nat × Nat)) : (word L).count true = ones L := by
  induction L with
  | nil => simp [word,ones]
  | cons p L ih =>
    simp only [word,List.flatMap_cons,List.count_append] at ih ⊢
    rw [ih]; simp [block,ones,List.count_replicate]

/-- A list of the right length as a `DD.Word`. -/
def toWord (n : Nat) (l : List Bool) : Word n := fun i => l.getD i.val false

theorem rot_swap {n : Nat} (hn : 0<n) (a b : List Bool) (h : (a++b).length = n) :
    toWord n (b++a) = rot hn (toWord n (a++b)) a.length := by
  funext j
  have jl := j.isLt
  simp only [List.length_append] at h
  simp only [toWord,rot]
  by_cases t : j.val < b.length
  · have e : (a.length + j.val) % n = a.length + j.val := Nat.mod_eq_of_lt (by omega)
    rw [e,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_append_left t,List.getElem?_append_right (by omega)]
    simp
  · have e : (a.length + j.val) % n = j.val - b.length := by
      rw [show a.length + j.val = (j.val - b.length) + n by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)]

theorem rotPairs {n : Nat} (hn : 0<n) (p : Nat × Nat) (L : List (Nat × Nat))
    (h : size (p::L) = n) :
    toWord n (word (L ++ [p])) = rot hn (toWord n (word (p::L))) (p.1+p.2) := by
  have w : word (p::L) = block p ++ word L := by simp [word]
  have v : word (L ++ [p]) = word L ++ block p := by simp [word,List.flatMap_append]
  rw [v,w]
  have hl : (block p ++ word L).length = n := by rw [←w,runs_length,h]
  have := rot_swap hn (block p) (word L) hl
  simpa [block] using this

theorem word_cons (p : Nat × Nat) (L : List (Nat × Nat)) : word (p::L) = block p ++ word L := by
  simp [word]

theorem diff_one (u r : List Bool) (c d : Bool) : ∀ i, i ≠ u.length →
    (u ++ c :: r).getD i false = (u ++ d :: r).getD i false := by
  induction u with
  | nil => intro i h; cases i with
    | zero => simp at h
    | succ i => simp
  | cons a u ih => intro i h; cases i with
    | zero => simp
    | succ i => simpa using ih i (by simpa using h)

theorem split_word (pre post : List (Nat × Nat)) (o j k : Nat) :
    word (pre ++ (o, j+1+k) :: post) = (word pre ++ (List.replicate o true ++ List.replicate j false)) ++
      false :: (List.replicate k false ++ word post) := by
  rw [word_append,word_cons]
  simp only [block]
  rw [show j+1+k = j+(k+1) by omega,← List.replicate_append_replicate,List.replicate_succ]
  simp

theorem split_word' (pre post : List (Nat × Nat)) (o j k : Nat) :
    word (pre ++ (o, j) :: (1, k) :: post) = (word pre ++ (List.replicate o true ++ List.replicate j false)) ++
      true :: (List.replicate k false ++ word post) := by
  rw [word_append,word_cons,word_cons]
  simp [block]

/-- Splitting a zeros run changes exactly one position. -/
theorem split_edge (pre post : List (Nat × Nat)) (o j k : Nat) :
    let x := word (pre ++ (o, j+1+k) :: post)
    let y := word (pre ++ (o, j) :: (1, k) :: post)
    x.length = y.length ∧ ∃ q, q < x.length ∧ x.getD q false ≠ y.getD q false ∧
      ∀ i, i ≠ q → x.getD i false = y.getD i false := by
  intro x y
  have hx : x = _ := split_word pre post o j k
  have hy : y = _ := split_word' pre post o j k
  generalize word pre ++ (List.replicate o true ++ List.replicate j false) = u at hx hy
  generalize List.replicate k false ++ word post = t at hx hy
  rw [hx,hy]
  refine ⟨by simp,u.length,by simp,?_,diff_one u t false true⟩
  simp [List.getD_eq_getElem?_getD]

theorem edge_of_lists {n : Nat} (hn : 0<n) (x y : List Bool) (hx : x.length = n)
    (h : ∃ q, q < x.length ∧ x.getD q false ≠ y.getD q false ∧
      ∀ i, i ≠ q → x.getD i false = y.getD i false) :
    Edge (stream hn (toWord n x)) (stream hn (toWord n y)) n := by
  obtain ⟨q,ql,d,s⟩ := h
  refine ⟨q,by omega,?_,?_⟩
  · simpa [stream,toWord,Nat.mod_eq_of_lt (show q<n by omega)] using d
  · intro i il ne
    simpa [stream,toWord,Nat.mod_eq_of_lt il] using s i ne

theorem unrot {n : Nat} (hn : 0<n) (x : Word n) (a : Nat) : rot hn (rot hn x a) (n - a % n) = x := by
  have h1 := Nat.mod_add_div a n
  have h2 := Nat.mod_lt a hn
  have e : a + (n - a % n) = n * (a / n + 1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [rot_add,← rot_red,e,Nat.mul_mod_right,rot_nil]

/-- Adjacency in the rotation quotient for a split, for arbitrary rotations of either side. -/
theorem split_adj {n : Nat} (hn : 0<n) (pre post : List (Nat × Nat)) (o j k a b : Nat)
    (h : size (pre ++ (o, j+1+k) :: post) = n) :
    OrbAdj hn (rot hn (toWord n (word (pre ++ (o, j+1+k) :: post))) a)
      (rot hn (toWord n (word (pre ++ (o, j) :: (1, k) :: post))) b) := by
  obtain ⟨_,q⟩ := split_edge pre post o j k
  have hx : (word (pre ++ (o, j+1+k) :: post)).length = n := by rw [runs_length,h]
  refine ⟨n - a % n, n - b % n, ?_⟩
  rw [unrot,unrot]
  exact edge_of_lists hn _ _ hx q
end RunWords

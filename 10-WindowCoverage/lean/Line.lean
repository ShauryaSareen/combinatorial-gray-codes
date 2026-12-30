import Std

/- Words on an alphabet of arbitrary finite size. Walk counts vertices, including
the initial one. Splitting a walk into two nonempty parts costs one edge. -/
namespace Line
abbrev W := List Nat
abbrev Z (i : Nat) : W := List.replicate i 0
def valid (q : Nat) (x : W) := ∀ a ∈ x, a < q
def wt (x : W) := x.countP (· != 0)
def Reads (x w : W) : Prop :=
  (∃ i r s, x.drop i ++ Z r = w ++ s) ∨ (∃ a s, Z a ++ x = w ++ s)
def Adj (x y : W) : Prop := ∃ p s : W, ∃ a b : Nat, a ≠ b ∧ x = p++a::s ∧ y = p++b::s
abbrev Pred := W → Prop
inductive Walk : W → W → Nat → Pred → Prop
  | one (x : W) : Walk x x 1 (fun w => w=x)
  | glue {x y z t : W} {m n : Nat} {p q : Pred} :
    Walk x y m p → Adj y z → Walk z t n q → Walk x t (m+n) (fun w => p w ∨ q w)

def Covers (q k width B m : Nat) := ∃ y p, Walk (Z width) y (m+1) p ∧
    (∀ x, p x → valid q x ∧ wt x ≤ B) ∧
    (∀ w : W, w.length = k → valid q w → ∃ x, p x ∧ Reads x w)

variable {x y z t : W} {m n : Nat} {p r : Pred}

theorem Adj.symm (e : Adj x y) : Adj y x := by
  obtain ⟨u,v,a,b,h,rfl,rfl⟩ := e
  exact ⟨u,v,b,a,Ne.symm h,rfl,rfl⟩

theorem Adj.cons (e : Adj x y) (i : Nat) : Adj (i::x) (i::y) := by
  obtain ⟨u,v,a,b,h,rfl,rfl⟩ := e
  exact ⟨i::u,v,a,b,h,rfl,rfl⟩

theorem Adj.bounds (e : Adj x y) : y.length=x.length ∧ wt y ≤ wt x+1 := by
  obtain ⟨u,v,a,b,h,rfl,rfl⟩ := e
  simp [wt,List.countP_append,List.countP_cons]
  split <;> split <;> omega

theorem Walk.exactly (w : Walk x y m p) (h : ∀ a, p a ↔ r a) : Walk x y m r :=
  (show p=r from funext fun a => propext (h a)) ▸ w

theorem Walk.rev (w : Walk x y m p) : Walk y x m p := by
  induction w with
  | one x => exact .one x
  | glue _ e _ left right =>
    rw [Nat.add_comm]
    exact (right.glue e.symm left).exactly (fun _ => or_comm)

theorem Walk.cons (w : Walk x y m p) (i : Nat) :
    Walk (i::x) (i::y) m (fun v => ∃ u, p u ∧ v=i::u) := by
  induction w with
  | one x => exact (Walk.one _).exactly (by simp)
  | glue _ e _ left right =>
    apply (left.glue (e.cons i) right).exactly
    intro a
    constructor
    · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
      · exact ⟨u,.inl h,rfl⟩
      · exact ⟨u,.inr h,rfl⟩
    · rintro ⟨u,h|h,rfl⟩
      · exact .inl ⟨u,h,rfl⟩
      · exact .inr ⟨u,h,rfl⟩

theorem Walk.info (w : Walk x y m p) :
    0 < m ∧ p x ∧ p y ∧ (∀ u, p u → u.length=x.length) ∧ wt y+1 ≤ wt x+m := by
  induction w with
  | one x => simp
  | @glue x y z t m n p r a e b ih jh =>
    obtain ⟨l,w⟩ := e.bounds
    have g := ih.2.2.2.1 _ ih.2.2.1
    refine ⟨by omega,.inl ih.2.1,.inr jh.2.2.1,?_,by omega⟩
    rintro u (h|h)
    · exact ih.2.2.2.1 _ h
    · rw [jh.2.2.2.1 _ h,l,g]

theorem Walk.bag (w : Walk x y m p) :
    ∃ L : List W, L.length=m ∧ ∀ u, p u ↔ u ∈ L := by
  induction w with
  | one x => exact ⟨[x],rfl,by simp⟩
  | glue _ _ _ left right =>
    obtain ⟨A,a,b⟩ := left
    obtain ⟨D,d,e⟩ := right
    exact ⟨A++D,by simp [a,d],by simp [b,e]⟩

theorem Walk.heavy (w : Walk x y m p) :
    ∃ L : List W, L.length ≤ m-(2-wt x) ∧ ∀ u, p u → 2 ≤ wt u → u ∈ L := by
  induction w with
  | one x =>
    by_cases h : 2 ≤ wt x
    · exact ⟨[x],by simp;omega,by simp⟩
    · exact ⟨[],Nat.zero_le _,by simp;omega⟩
  | @glue x y z t m n p r a e b left right =>
    obtain ⟨A,c,d⟩ := left
    obtain ⟨D,f,g⟩ := right
    have := a.info
    have := e.bounds
    refine ⟨A++D,by rw [List.length_append];omega,?_⟩
    rintro u (h|h) l
    · exact List.mem_append_left _ (d _ h l)
    · exact List.mem_append_right _ (g _ h l)

theorem le_of_subset {α : Type} [DecidableEq α] {A D : List α}
    (h : A.Nodup) (s : ∀ u ∈ A, u ∈ D) : A.length ≤ D.length := by
  induction A generalizing D with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    obtain ⟨d,e⟩ := List.nodup_cons.mp h
    have mem := s a (by simp)
    have f := ih (D:=D.erase a) e (by
      intro u hu
      rw [List.mem_erase_of_ne (by rintro rfl;contradiction)]
      exact s u (.tail _ hu))
    rw [List.length_erase_of_mem mem] at f
    have := List.length_pos_iff.mpr (show D ≠ [] by rintro rfl; simp at mem)
    simp
    omega

-- A reflected Gray listing over any nonempty, repetition-free digit sets.
def rows (s : List Nat) (p : Pred) : Pred :=
  fun w => ∃ a ∈ s, ∃ v, p v ∧ w = a::v

theorem snake (a : Nat) (s : List Nat) (h : (a::s).Nodup) (w : Walk x y m p) :
    ∃ z, Walk (a::x) z ((a::s).length*m) (rows (a::s) p) := by
  induction s generalizing a x y with
  | nil =>
    refine ⟨a::y,?_⟩
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
    exact (w.cons a).exactly (by simp [rows])
  | cons b s ih =>
    obtain ⟨d,e⟩ := List.nodup_cons.mp h
    obtain ⟨z,t⟩ := ih b e w.rev
    have edge : Adj (a::y) (b::y) := ⟨[],y,a,b,by intro eq; simp [eq] at d,rfl,rfl⟩
    rw [List.length_cons (a:=a),Nat.add_mul,Nat.one_mul,Nat.add_comm (_*m)]
    refine ⟨z,((w.cons a).glue edge t).exactly ?_⟩
    simp [rows, or_and_right, exists_or]

theorem rangeRows (s : List Nat) (h : s.Nodup) {L : List W} (d : L.Nodup) :
    ∃ D : List W, D.Nodup ∧ D.length=s.length*L.length ∧
      ∀ u, u ∈ D ↔ rows s (fun w => w ∈ L) u := by
  induction s with
  | nil => exact ⟨[],by simp,by simp,by simp [rows]⟩
  | cons a s ih =>
    obtain ⟨e,f⟩ := List.nodup_cons.mp h
    obtain ⟨D,g,k,b⟩ := ih f
    refine ⟨L.map (List.cons a) ++ D,?_,by simp [k,Nat.add_mul,Nat.add_comm],?_⟩
    · apply List.nodup_append.mpr
      refine ⟨?_,g,?_⟩
      · unfold List.Nodup at *
        simpa [List.pairwise_map] using d
      · intro u hu v hv eq
        subst v
        obtain ⟨l,ll,rfl⟩ := List.mem_map.mp hu
        obtain ⟨i,hi,j,_,r⟩ := (b _).mp hv
        have := (List.cons.inj r).1
        exact e (this.symm ▸ hi)
    · simp [b,rows, or_and_right,exists_or,eq_comm]
end Line

import Rectangle

/- Fixed excess width. A gap is specified by its left and right words. -/
namespace Line.Gap
abbrev Pair := W × W
abbrev Entry := W × Pair

def fits (x : Pair) (a b : W) : Prop :=
  (∃ i l, Z i ++ x.1 = l ++ a) ∧ (∃ j r, x.2 ++ Z j = b ++ r)

def choice (q r h : Nat) (x : Pair) :=
  x.1.length+x.2.length = r+h-1 ∧ valid q x.1 ∧ valid q x.2

def Cover (q r h : Nat) (L : List Pair) : Prop :=
  (∀ x ∈ L, choice q r h x) ∧
  ∀ a b : W, words q r (a++b) → ∃ x ∈ L, fits x a b

def Minimum (q r h T : Nat) : Prop :=
  (∃ L, Cover q r h L ∧ L.length=T) ∧ ∀ L, Cover q r h L → T ≤ L.length

def cut (m : Nat) (x : W) (j : Nat) : Entry :=
  (((x.drop j).take m), x.take j, x.drop (j+m))

theorem length_flat {α β : Type} (L : List α) (f : α → List β) (m : Nat)
    (e : ∀ a, (f a).length=m) : (L.flatMap f).length=L.length*m := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,Nat.add_mul];omega

theorem parts {q i : Nat} {x : W} (v : valid q x) :
    valid q (x.take i) ∧ valid q (x.drop i) :=
  ⟨fun a h => v a (List.mem_of_mem_take h), fun a h => v a (List.mem_of_mem_drop h)⟩

theorem minimum_exists (q r h : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    ∃ T, Minimum q r h T ∧ T ≤ (r+1)*q^r := by
  obtain ⟨D,_,e,u⟩ := (allWords q r (by omega)).2
  let f := fun i : Nat => D.map (fun w => (w.take i, w.drop i++Z (h-1)))
  let L := (List.range (r+1)).flatMap f
  have le : L.length = (r+1)*q^r := by
    unfold L
    rw [length_flat _ _ (q^r) (by simp [f,e]),List.length_range]
  have cov : Cover q r h L := by
    constructor
    · intro x hx
      obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
      obtain ⟨l,v⟩ := (u w).mp hw
      exact ⟨by simp [Z,l];omega,(parts v).1,
        (valid_append _ _ _).mpr ⟨(parts v).2,valid_Z (by omega) _⟩⟩
    · intro a b y
      have l := y.1
      simp at l
      refine ⟨(a,b++Z (h-1)),?_,⟨0,[],by simp [Z]⟩,⟨0,Z (h-1),by simp [Z]⟩⟩
      apply List.mem_flatMap.mpr
      refine ⟨a.length,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨a++b,(u _).mpr y,?_⟩⟩
      simp
  suffices ∀ n, ∀ A, Cover q r h A → A.length=n → ∃ T, Minimum q r h T ∧ T ≤ n by
    exact this _ _ cov le
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A a b
    by_cases s : ∃ U, Cover q r h U ∧ U.length<n
    · obtain ⟨U,d,c⟩ := s
      obtain ⟨t,u,g⟩ := ih _ c _ d rfl
      exact ⟨t,u,by omega⟩
    · exact ⟨n,⟨⟨A,a,b⟩,fun U d => Nat.le_of_not_gt (fun c => s ⟨U,d,c⟩)⟩,Nat.le_refl _⟩

theorem padded {x w : W} (h : Reads x w) :
    ∃ i j l r, Z i ++ x ++ Z j = l ++ w ++ r := by
  rcases h with ⟨s,j,r,e⟩ | ⟨i,r,e⟩
  · refine ⟨0,j,x.take s,r,?_⟩
    rw [List.append_assoc (x.take s),←e,←List.append_assoc,List.take_append_drop]
    rfl
  · exact ⟨i,0,[],r,by simpa [Z] using e⟩

theorem blankPart (a b : W) (i : Nat) (h : a++b=Z i) : b=Z b.length := by
  have e := congrArg (List.drop a.length) h
  have l := congrArg List.length h
  simp [Z] at l e
  rw [show i-a.length=b.length by omega] at e
  exact e

theorem spill (u z s X : W) (i m : Nat) (hm : z.length=m+1)
    (h : Z i ++ X = u ++ (z ++ s)) (e : u.length < i) :
    u=Z u.length ∧ ∃ v : W, v.length=m ∧ z=0::v := by
  have a := congrArg (List.take u.length) h
  rw [List.take_append_of_le_length (by simp [Z];omega), List.take_replicate,
      Nat.min_eq_left (by omega), List.take_append_of_le_length (Nat.le_refl _),
      List.take_length] at a
  refine ⟨a.symm,?_⟩
  have b := congrArg (List.drop u.length) h
  rw [List.drop_append_of_le_length (by simp [Z];omega),List.drop_replicate,
      List.drop_append_of_le_length (Nat.le_refl _),List.drop_length,List.nil_append] at b
  obtain ⟨k,g⟩ : ∃ k, i-u.length=k+1 := ⟨i-u.length-1,by omega⟩
  rw [g,List.replicate_succ] at b
  cases z with
  | nil => simp at hm
  | cons c v =>
    have d := (List.cons.inj b).1
    exact ⟨v,by simpa using hm,by rw [d]⟩

theorem deletion (a b z x : W) (m r h : Nat) (hm : z.length=m+1)
    (hx : x.length=r+(m+1)+h-1) (occ : Reads x (a++z++b)) :
    (∃ j, j < r+h ∧ (cut (m+1) x j).1=z ∧ fits (cut (m+1) x j).2 a b) ∨
    (a=Z a.length ∧ ∃ v : W, v.length=m ∧ z=0::v) ∨
    (b=Z b.length ∧ ∃ v : W, v.length=m ∧ z=v++[0]) := by
  obtain ⟨i,d,l,s,e⟩ := padded occ
  have f : Z i ++ (x++Z d) = (l++a) ++ (z++(b++s)) := by simpa using e
  have n := congrArg List.length f
  simp only [List.length_append,List.length_replicate] at n
  by_cases left : (l++a).length < i
  · obtain ⟨u,v⟩ := spill _ _ _ _ _ m hm f left
    exact .inr (.inl ⟨blankPart _ _ _ u,v⟩)
  by_cases right : (b++s).length < d
  · have g : Z d ++ (x.reverse++Z i) =
        (s.reverse++b.reverse) ++ (z.reverse++(a.reverse++l.reverse)) := by
      simpa [Z] using congrArg List.reverse f
    obtain ⟨u,v,vlen,vz⟩ := spill _ _ _ _ _ m (by simp [hm]) g (by simpa [Nat.add_comm] using right)
    exact .inr (.inr ⟨by simpa [Z] using congrArg List.reverse (blankPart _ _ _ u),
      v.reverse,by simp [vlen],by simpa using congrArg List.reverse vz⟩)
  let j := (l++a).length-i
  simp only [List.length_append] at left right
  have je : j = l.length+a.length-i := by simp [j]
  have l1 : j+(m+1) ≤ x.length := by omega
  have f' : (Z i ++ x.take j) ++ (x.drop j ++ Z d) = (l++a) ++ (z++(b++s)) := by
    simpa [List.append_assoc,←List.append_assoc (x.take j) (x.drop j)] using f
  obtain ⟨u,v⟩ := List.append_inj f' (by simp [Z];omega)
  have v' : ((x.drop j).take (m+1)) ++ (x.drop (j+(m+1)) ++ Z d) = z++(b++s) := by
    rw [←List.drop_drop,←List.append_assoc,List.take_append_drop]
    exact v
  obtain ⟨c,g⟩ := List.append_inj v' (by simp;omega)
  exact .inl ⟨j,by omega,c,⟨i,l,u⟩,⟨d,s,g⟩⟩

-- The reverse implication needed for the insertion construction.
theorem insert {x : Pair} {a b : W} (h : fits x a b) (z : W)
    (size : a.length+b.length ≤ x.1.length+x.2.length) :
    Reads (x.1++z++x.2) (a++z++b) := by
  obtain ⟨⟨i,l,u⟩,⟨j,r,v⟩⟩ := h
  have e : (Z i ++ (x.1++z++x.2)) ++ Z j = l ++ ((a++z++b)++r) := by
    rw [List.append_assoc, List.append_assoc (x.1++z), v]
    simpa using congrArg (fun y => y++z++b++r) u
  have len := congrArg List.length e
  simp [Z] at len
  have ul := congrArg List.length u
  simp [Z] at ul
  by_cases g : i ≤ l.length
  · left
    refine ⟨l.length-i,j,r,?_⟩
    have f := congrArg (List.drop l.length) e
    rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by simp [Z];omega),
      List.nil_append,List.length_replicate,List.drop_append_of_le_length (by simp;omega),
      List.drop_append_of_le_length (Nat.le_refl _),List.drop_length,List.nil_append] at f
    exact f
  · right
    have f := congrArg (List.drop l.length) e
    rw [List.append_assoc,List.drop_append_of_le_length (by simp [Z];omega),List.drop_replicate,
      List.drop_append_of_le_length (Nat.le_refl _),List.drop_length,List.nil_append] at f
    -- Requires target length at most board length.
    rw [←List.append_assoc (List.replicate _ _) _ (Z j)] at f
    refine ⟨i-l.length,r.take ((Z (i-l.length) ++ (x.1++z++x.2)).length - (a++z++b).length),?_⟩
    have a1 := congrArg (List.take ((Z (i-l.length) ++ (x.1++z++x.2)).length)) f
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.take_append, List.take_of_length_le (by simp [Z];omega)] at a1
    exact a1
end Line.Gap

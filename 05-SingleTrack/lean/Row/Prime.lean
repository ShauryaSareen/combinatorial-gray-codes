import Row.Finite
namespace DD
variable {n : Nat} {x y : W}

/-- All walks here are on ordinary lists, with a condition at each consecutive pair. -/
def Walk {α : Type} (E : α → α → Prop) (L : List α) : Prop :=
  ∀ a b u v, L = u ++ a :: b :: v → E a b

theorem next_prime (h : Next n x y) (hp : Prime n) : Edge x y n := by
  by_cases hh : Constant x
  · apply forward h
    intro i l u v
    clear l u v
    have b : x 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro z
      have t := lead1 z h.lt.le
      have q : y = x := by
        funext j
        rw [hh j,z]
        exact lead1 t (h.sy j)
      exact irr _ (q ▸ h.lt)
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [P,hh i,b]
      simp [ih]
  exact prime_forward h hp hh

theorem bound (x : W) (m : Nat) : value x m < 2^m := by
  induction m with
  | zero => simp [value]
  | succ m ih => rw [value,Nat.pow_succ];cases P x (m+1) <;> simp <;> omega

theorem rankUnique (p : Per x n) (q : Per y n) (hn : 0<n)
    (e : value x n = value y n) : x=y :=
  LeG.antisym (fun b => by have := (rank_lt q p hn).mpr b;omega)
    (fun b => by have := (rank_lt p q hn).mpr b;omega)

theorem orderedWords (hn : 0<n) (m : Nat) :
    ∃ l : List W, (∀ x, x ∈ l ↔ Per x n ∧ Small x ∧ value x n < m) ∧
      l.Pairwise (fun x y => value x n < value y n) := by
  induction m with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ m ih =>
    obtain ⟨l,a,b⟩ := ih
    by_cases c : ∃ x, Per x n ∧ Small x ∧ value x n = m
    · obtain ⟨x,p,s,f⟩ := c
      refine ⟨l ++ [x],fun y => ?_,?_⟩
      · rw [List.mem_append,a,List.mem_singleton]
        constructor
        · rintro (⟨q,t,r⟩|rfl)
          · exact ⟨q,t,by omega⟩
          exact ⟨p,s,by omega⟩
        rintro ⟨q,t,r⟩
        by_cases d : value y n = m
        · exact Or.inr (rankUnique q p hn (d.trans f.symm))
        exact Or.inl ⟨q,t,by omega⟩
      rw [List.pairwise_append]
      refine ⟨b,by simp,?_⟩
      intro y h z e
      obtain rfl := List.mem_singleton.mp e
      exact f.symm ▸ ((a y).mp h).2.2
    refine ⟨l,fun x => ?_,b⟩
    rw [a]
    constructor
    · exact fun t => ⟨t.1,t.2.1,Nat.lt_succ_of_lt t.2.2⟩
    rintro ⟨p,s,g⟩
    have d : value x n ≠ m := fun e => c ⟨x,p,s,e⟩
    exact ⟨p,s,by omega⟩

theorem brgc (hn : 0<n) :
    ∃ l : List W, (∀ x, x ∈ l ↔ Per x n ∧ Small x) ∧
      l.Pairwise (fun x y => value x n < value y n) ∧ Walk (Next n) l := by
  obtain ⟨l,m,s⟩ := orderedWords hn (2^n)
  have mem : ∀ x, x ∈ l ↔ Per x n ∧ Small x := by
    intro x; rw [m];exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,bound x n⟩⟩
  refine ⟨l,mem,s,?_⟩
  rintro a b u v rfl
  obtain ⟨p,A⟩ := (mem a).mp (by simp)
  obtain ⟨q,B⟩ := (mem b).mp (by simp)
  rw [List.pairwise_append,List.pairwise_cons,List.pairwise_cons] at s
  have ab := s.2.1.1 b (by simp)
  refine ⟨hn,p,q,A,B,(rank_lt p q hn).mp ab,?_⟩
  intro z r C i j
  have d := (rank_lt p r hn).mpr i
  have e := (rank_lt r q hn).mpr j
  have t := (mem z).mpr ⟨r,C⟩
  simp only [List.mem_append,List.mem_cons] at t
  rcases t with t|rfl|rfl|t
  · have := s.2.2 z t a (by simp);omega
  · omega
  · omega
  · have := s.2.1.2.1 z t;omega

/-- Exactly one representative from every rotation orbit. The stream encoding
is only a convenience. The existential list itself consists of finite words. -/
def Code (hn : 0<n) (l : List (Word n)) : Prop :=
  l.Nodup ∧ (∀ a : Word n, ∃ b, b ∈ l ∧ (∃ i, i<n ∧ rot hn a i=b) ∧
    ∀ c, c ∈ l → ∀ j, j<n → rot hn a j=c → c=b) ∧
  Walk (fun a b => hamming hn a b=1) l

theorem P17_prime (hn : 0<n) (hp : Prime n) : ∃ l, Code hn l := by
  obtain ⟨l,m,s,w⟩ := brgc hn
  have mem : ∀ b, b ∈ l.map (takeBits n) ↔ Small (stream hn b) := by
    intro b
    rw [List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩
      rw [periodic_take hn ((m x).mp h).1]
      exact ((m x).mp h).2
    exact fun h => ⟨_,(m _).mpr ⟨periodic hn b,h⟩,readback hn b⟩
  refine ⟨l.map (takeBits n),?_,?_,?_⟩
  · change (l.map (takeBits n)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    have sub : ∀ t : List W, (∀ x, x ∈ t → Per x n) →
        t.Pairwise (fun x y => value x n < value y n) →
        t.Pairwise (fun x y => takeBits n x ≠ takeBits n y) := by
      intro t
      induction t with
      | nil => simp
      | cons a t ih =>
        intro h r
        rw [List.pairwise_cons] at r ⊢
        refine ⟨?_,ih (fun x e => h x (by simp [e])) r.2⟩
        intro b e f
        have g := congrArg (stream hn) f
        rw [periodic_take hn (h a (by simp)),periodic_take hn (h b (by simp [e]))] at g
        have z := r.1 b e
        rw [g] at z
        omega
    exact sub l (fun x e => ((m x).mp e).1) s
  · intro a
    obtain ⟨i,u,A⟩ := leastRot (periodic hn a) hn
    refine ⟨rot hn a i,(mem _).mpr (by rwa [stream_rot]),⟨i,u,rfl⟩,?_⟩
    rintro _ h j d rfl
    have B := (mem _).mp h
    rw [stream_rot] at B
    have g := B (n-j+i)
    have f := A (n-i+j)
    rw [rr,show j+(n-j+i)=n+i by omega,(periodic hn a).add] at g
    rw [rr,show i+(n-i+j)=n+j by omega,(periodic hn a).add] at f
    have e := congrArg (takeBits n) (g.antisym f)
    rwa [←stream_rot,←stream_rot,readback,readback] at e
  intro a b u v eq
  obtain ⟨p,q,r,t,z⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨x,y,rfl,rfl,f⟩ := List.map_eq_cons_iff.mp z
  obtain ⟨c,d,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp f
  have g := w x c p d r
  unfold hamming
  rw [periodic_take hn g.px,periodic_take hn g.py]
  exact (next_prime g hp).one
end DD

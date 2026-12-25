import Small
namespace P62
set_option maxHeartbeats 2000000
variable {n i j x : Nat} {p q a b c d : P}

def unpack : Nat → P → P
| n+1, x::p => (unpack n p).insertIdx (x-1) n
| _, _ => []

theorem decodes (h : legal n p) : (unpack n p).Perm (List.range n) := by
  induction n generalizing p with
  | zero => cases p <;> first | exact .refl _ | contradiction
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
      have t := ih h.2
      have e := t.length_eq
      rw [List.length_range] at e
      rw [unpack,List.range_succ]
      exact (List.perm_insertIdx _ _ (by omega)).trans ((t.cons n).trans
        (List.perm_append_comm (l₁:=[n])))

theorem splitAt (h : i≤p.length) (x : Nat) :
    p.insertIdx i x = p.take i ++ x :: p.drop i := by
  induction p generalizing i with
  | nil => simp at h;subst i;rfl
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp at h
      exact congrArg (List.cons a) (ih h)

theorem injectInsert (h : i≤p.length) (k : j≤q.length)
    (u : n ∉ p) (v : n ∉ q) (e : p.insertIdx i n = q.insertIdx j n) :
    i=j ∧ p=q := by
  induction i generalizing p q j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,(List.cons.inj e).2⟩
    | succ j =>
      cases q with
      | nil => simp at k
      | cons y q =>
        have w : n=y := (List.cons.inj e).1
        exact False.elim (v (by simp [w]))
  | succ i ih =>
    cases p with
    | nil => simp at h
    | cons x p =>
      cases j with
      | zero =>
        have w : x=n := (List.cons.inj e).1
        exact False.elim (u (by simp [w]))
      | succ j =>
        cases q with
        | nil => simp at k
        | cons y q =>
          simp at h k u v
          obtain ⟨g,t⟩ := List.cons.inj e
          obtain ⟨rfl,rfl⟩ := ih h k u.2 v.2 t
          simp [g]

theorem unique (h : legal n p) (k : legal n q) (e : unpack n p=unpack n q) : p=q := by
  induction n generalizing p q with
  | zero => cases p <;> cases q <;> first | rfl | contradiction
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      cases q with
      | nil => contradiction
      | cons y q =>
        simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h k
        have f := decodes h.2
        have g := decodes k.2
        rw [unpack,unpack] at e
        have c := f.length_eq; have d := g.length_eq
        simp at c d
        obtain ⟨m,t⟩ := injectInsert (by omega) (by omega)
          (fun v => by have := f.mem_iff.mp v;simp at this)
          (fun v => by have := g.mem_iff.mp v;simp at this) e
        rw [ih h.2 k.2 t,show x=y by omega]

theorem allWords (h : p.Perm (List.range n)) : ∃ z, legal n z ∧ unpack n z=p := by
  induction n generalizing p with
  | zero =>
    simp at h; exact ⟨[],rfl,by rw [h];rfl⟩
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr (by simp : n ∈ List.range (n+1)))
    rw [List.range_succ] at h
    have t : (a++b).Perm (List.range n) := by
      apply List.Perm.cons_inv (a:=n)
      have d : (a++b).insertIdx a.length n=a++n::b := by
        rw [splitAt (by simp)];simp
      have g := List.perm_insertIdx n (a++b) (i:=a.length) (by simp)
      rw [d] at g
      exact g.symm.trans (h.trans List.perm_append_comm)
    obtain ⟨z,u,v⟩ := ih t
    have c := t.length_eq;simp at c
    refine ⟨(a.length+1)::z,insertOK u (by omega) (by omega),?_⟩
    rw [unpack,v, Nat.add_sub_cancel,splitAt (by simp)];simp

def Adj (p q : P) (i : Nat) :=
  ∃ (a b : P) (x y : Nat), i=a.length+1 ∧ p=a++x::y::b ∧ q=a++y::x::b

theorem insLeft (u : i≤a.length) (b : P) : (a++b).insertIdx i n=a.insertIdx i n++b := by
  induction a generalizing i with
  | nil => simp at u;subst i;rfl
  | cons x a ih =>
    cases i with
    | zero => rfl
    | succ i => simp at u;exact congrArg (List.cons x) (ih u)

theorem insRight (a b : P) (i : Nat) :
    (a++b).insertIdx (a.length+i) n=a++b.insertIdx i n := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.length_cons,show a.length+1+i=a.length+i+1 by omega]
    exact congrArg (List.cons x) ih

theorem Swap.real (h : Swap n p q i) : Adj (unpack n p) (unpack n q) i := by
  induction h with
  | rev _ ih =>
    obtain ⟨a,b,x,y,t,r,s⟩ := ih
    exact ⟨a,b,y,x,t,s,r⟩
  | @across n x p g u v =>
    have l := (decodes g).length_eq;rw [List.length_range] at l
    have e := List.take_append_drop (x-1) (unpack n p)
    generalize adef : (unpack n p).take (x-1) = a at e
    have al : a.length=x-1 := by rw [←adef,List.length_take,l];omega
    cases bdef : (unpack n p).drop (x-1) with
    | nil => rw [bdef,List.append_nil] at e;rw [e] at al;omega
    | cons y b =>
      rw [bdef] at e
      refine ⟨a,b,n,y,by omega,?_,?_⟩
      · rw [unpack,splitAt (by omega),adef,bdef]
      rw [unpack,←e,show x+1-1=a.length+1 by omega,insRight];rfl
  | @before n x p q i _ u _ ih =>
    obtain ⟨a,b,y,z,r,t,s⟩ := ih
    let k := x-1-(a.length+2)
    refine ⟨a,b.insertIdx k n,y,z,r,?_,?_⟩ <;>
      rw [unpack] <;> first | rw [t] | rw [s]
    all_goals rw [show x-1=a.length+(k+2) by unfold k;omega,insRight];rfl
  | @after n x p q i _ l u ih =>
    obtain ⟨a,b,y,z,r,t,s⟩ := ih
    have e : x-1≤a.length := by omega
    exact ⟨a.insertIdx (x-1) n,b,y,z,by rw [List.length_insertIdx,if_pos e,r],
      by rw [unpack,t,insLeft e],by rw [unpack,s,insLeft e]⟩

/-- Source vertex and outgoing label, followed through the specified final
vertex. Concatenations meet exactly at the previous destination. -/
inductive Follow : P → List (P × Nat) → P → Prop where
| edge {p q i} : Adj p q i → Follow p [(p,i)] q
| join {p q s l m} : Follow p l q → Follow q m s → Follow p (l++m) s

theorem Travel.real {f : Hist} {u : Labels} (h : Travel n p q f u) :
    ∃ L, Follow (unpack n p) L (unpack n q) ∧
      (∀ z, z ∈ L.map Prod.fst → z.Perm (List.range n)) ∧
      (∀ z, legal n z → (((L.map Prod.fst).count (unpack n z) : Nat) : Int)=f z) ∧
      (∀ i, (((L.map Prod.snd).count i : Nat) : Int)=u i) := by
  induction h with
  | @one p q i g =>
    refine ⟨_,.edge g.real,?_,?_,?_⟩
    · intro z h; simp at h;subst z; exact decodes g.ok.1
    · intro z a
      have e : unpack n p=unpack n z ↔ p=z :=
        ⟨unique g.ok.1 a,fun t => by rw [t]⟩
      by_cases b : p=z <;> simp [pt,e,b]
    intro j
    by_cases b : i=j <;> simp [hit,b]
  | join _ _ ih jh =>
    obtain ⟨l,h,b,c,d⟩ := ih
    obtain ⟨m,k,u,v,w⟩ := jh
    refine ⟨_,h.join k,?_,?_,?_⟩
    · intro z a
      rw [List.map_append,List.mem_append] at a
      exact a.elim (b z) (u z)
    · intro z a
      rw [List.map_append,List.count_append,Int.natCast_add,c _ a,v _ a]
    intro i;rw [List.map_append,List.count_append,Int.natCast_add,d,w]

/-- P62 in ordinary one-line notation on symbols 0,...,n-1.
Every permutation occurs precisely once. All n-1 linear adjacent swap
frequencies agree, including the closing transition. -/
theorem balanced_permutations (n : Nat) (h : 5≤n) :
    ∃ (p : List Nat) (L : List (List Nat × Nat)), Follow p L p ∧
      (∀ z, (L.map Prod.fst).count z = if z.isPerm (List.range n) then 1 else 0) ∧
      (∀ i j, 1≤i → i<n → 1≤j → j<n →
        (L.map Prod.snd).count i=(L.map Prod.snd).count j) := by
  obtain ⟨_,_,_,g,v,e⟩ := all_sizes n h
  obtain ⟨L,t,m,u,w⟩ := g.real
  refine ⟨_,_,t,?_,?_⟩
  · intro z
    split
    next hz =>
      obtain ⟨q,d,rfl⟩ := allWords (List.isPerm_iff.mp hz)
      have a := (u _ d).trans (v _ d)
      omega
    next hz => exact List.count_eq_zero.mpr (fun a => hz (List.isPerm_iff.mpr (m z a)))
  intro i j a b c d
  have s := e i j a b c d
  rw [←w,←w] at s;omega
#print axioms balanced_permutations
end P62

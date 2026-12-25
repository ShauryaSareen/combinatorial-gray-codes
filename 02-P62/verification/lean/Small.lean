import Assembly
namespace P62
set_option maxHeartbeats 3000000
variable {n i j x : Nat} {p q a : P}
def index : Nat → P → Nat
| n+1, x::p => x-1+(n+1)*index n p
| _, _ => 0

theorem index_lt (h : legal n p) : index n p < fact n := by
  induction n generalizing p with
  | zero => cases p <;> first | decide | contradiction
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
      have d := Nat.mul_le_mul_left (n+1) (ih h.2)
      rw [Nat.mul_succ] at d
      rw [index,fact,Nat.mul_comm (fact n)]
      omega

theorem index_inj (h : legal n p) (k : legal n q) (e : index n p=index n q) : p=q := by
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
        rw [index,index] at e
        have d := congrArg (fun i => i%(n+1)) e
        dsimp only at d
        rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : x-1<n+1),Nat.mod_eq_of_lt (by omega : y-1<n+1)] at d
        have t : x=y := by omega
        subst y
        have g := Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega) (Nat.add_left_cancel e)
        rw [ih h.2 k.2 g]

def go : Nat → P → Nat → Option P
| n+1, x::p, i =>
    if i=0 ∨ i>n then none
    else if x=i then some ((i+1)::p)
    else if x=i+1 then some (i::p)
    else (go n p (if i+1<x then i else i-1)).map (List.cons x)
| _, _, _ => none

theorem moved (h : legal n p) (e : go n p i=some q) : Swap n p q i := by
  induction n generalizing p q i with
  | zero => cases p <;> contradiction
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [go] at e
      split at e
      · contradiction
      split at e
      · obtain rfl := Option.some.inj e
        subst x
        exact .across h.2 (by omega) (by omega)
      split at e
      · obtain rfl := Option.some.inj e
        subst x
        exact .rev (.across h.2 (by omega) (by omega))
      obtain ⟨y,d,rfl⟩ := Option.map_eq_some_iff.mp e
      split at d
      · exact .before (ih h.2 d) (by omega) (by omega)
      have t := Swap.after (ih h.2 d) h.1.1 (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at t

def mask (n : Nat) (a : P) : P → List Nat → Option Nat
| p, [] => if p=a then some 0 else none
| p, i::l => do
    let q ← go n p i
    let m ← mask n a q l
    if m.testBit (index n p) then none else some (m ||| (1 <<< index n p))

def freq (i : Nat) (l : List Nat) : Int := ((l.count i : Nat) : Int)
def bitVal (m k : Nat) : Int := if m.testBit k then 1 else 0

theorem scan (h : legal n p) {l : List Nat} {m : Nat} (e : mask n a p l=some m) :
    (l=[] ∧ p=a ∧ m=0) ∨ (∃ f, Travel n p a f (fun i => freq i l) ∧
      ∀ z, legal n z → f z=bitVal m (index n z)) := by
  induction l generalizing p m with
  | nil =>
    rw [mask] at e;split at e
    · exact Or.inl ⟨rfl,by assumption,(Option.some.inj e).symm⟩
    contradiction
  | cons i l ih =>
    right
    rw [mask] at e
    cases u : go n p i with
    | none => simp [u] at e
    | some q =>
      cases v : mask n a q l with
      | none => simp [u,v] at e
      | some b =>
        simp [u,v] at e
        obtain ⟨d,rfl⟩ := e
        have g := moved h u
        have cnt : (fun j => freq j (i::l))=(fun j => hit i j+freq j l) := by
          funext j
          by_cases k : i=j
          · subst i;simp [freq,hit];omega
          simp [freq,hit,k]
        have rem : ∀ z, legal n z → bitVal (b ||| (1 <<< index n p)) (index n z)=
            pt p z+bitVal b (index n z) := by
          intro z a
          rw [bitVal,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
          by_cases k : p=z
          · subst z;simp [pt,bitVal,d]
          have t : index n p≠index n z := fun eq => k (index_inj h a eq)
          simp [pt,k,t,bitVal]
        rw [cnt]
        rcases ih g.ok.2.1 v with ⟨rfl,rfl,rfl⟩ | ⟨f,t,k⟩
        · refine ⟨pt p,?_,?_⟩
          · simpa [freq] using Travel.one g
          intro z a;rw [rem z a];simp [bitVal]
        exact ⟨_,(Travel.one g).join t,fun z a => by rw [rem z a,k z a]⟩

def test (n : Nat) (p : P) (l : List Nat) (v : Nat) :=
  legal n p && !l.isEmpty &&
  (mask n p p l == some (2^(fact n)-1)) &&
  ((List.range (n-1)).all fun j => l.count (j+1) == v)

theorem filled {k r : Nat} (h : k<r) : (2^r-1 : Nat).testBit k=true := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    have p : 0<2^r := Nat.pow_pos (by omega)
    cases k with
    | zero =>
      rw [Nat.testBit_zero,decide_eq_true_eq,Nat.pow_succ];omega
    | succ k =>
      rw [Nat.testBit_succ,Nat.pow_succ,show (2^r*2-1)/2=2^r-1 by omega]
      exact ih (by omega)

theorem checked {l : List Nat} {v : Nat} (h : test n p l v = true) : Balanced n := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨g,d⟩,s⟩,c⟩ := h
  rcases scan g s with ⟨rfl,_,_⟩ | ⟨f,t,u⟩
  · contradiction
  refine ⟨_,_,_,t,?_,?_⟩
  · intro z a;rw [u z a,bitVal,if_pos (filled (index_lt a))]
  intro i j w x y z
  have b : ∀ k, 1≤k → k<n → l.count k=v := by
    intro k a q
    simpa only [Nat.sub_add_cancel a] using c (k-1) (List.mem_range.mpr (by omega))
  unfold freq;rw [b i w x,b j y z]

set_option maxRecDepth 120000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 10000
def base5 : List Nat := [1, 4, 2, 4, 3, 2, 4, 3, 2, 1, 3, 1, 4, 2, 1, 3, 4, 2, 4, 3, 1, 2, 1, 3]
def tour5 := base5 ++ base5 ++ base5 ++ base5 ++ base5
theorem small5 : Balanced 5 := by
  apply checked (p:=[5, 4, 3, 2, 1]) (l:=tour5) (v:=30)
  decide +kernel
def base6 : List Nat := [4, 2, 5, 2, 4, 2, 1, 5, 1, 3, 4, 3, 5, 2, 1, 4, 1, 3, 4, 5, 2, 4, 2, 5, 3, 5, 2, 5, 3, 1, 4, 1, 2, 3, 2, 1, 3, 5, 3, 2, 1, 5, 3, 4, 1, 2, 1, 4, 2, 5, 1, 2, 4, 3, 5, 2, 1, 4, 1, 2, 5, 1, 2, 4, 1, 2, 4, 3, 4, 5, 2, 1, 2, 3, 1, 3, 2, 5, 2, 1, 4, 5, 3, 5, 4, 1, 3, 2, 3, 4, 2, 1, 5, 3, 5, 1, 2, 4, 3, 5, 4, 5, 1, 3, 2, 5, 1, 3, 4, 2, 5, 4, 2, 3, 1, 5, 1, 2, 4, 2, 1, 5, 3, 5, 1, 4, 3, 4, 2, 4, 3, 1, 2, 4, 3, 1, 3, 5, 4, 3, 4, 1, 3, 1, 2, 4, 2, 1, 2, 5, 4, 5, 3, 1, 4, 1, 5, 1, 3, 1, 4, 5, 3, 1, 2, 5, 3, 4, 1, 4, 3, 5, 3, 4, 5, 4, 2, 5, 3, 5, 4, 2, 4, 5, 1, 4, 3, 1, 3, 2, 3, 5, 1, 5, 4, 5, 3, 2, 5, 2, 4, 3, 2, 1, 4, 3, 4, 5, 2, 4, 3, 4, 1, 3, 4, 5, 1, 3, 1, 5, 2, 5, 4, 1, 5, 2, 5, 3, 2, 5, 2, 1, 3, 4, 1, 3, 2, 3, 5, 2]
def tour6 := base6 ++ base6 ++ base6
theorem small6 : Balanced 6 := by
  apply checked (p:=[6, 5, 4, 3, 2, 1]) (l:=tour6) (v:=144)
  decide +kernel
def base7 : List Nat := [3, 2, 6, 5, 4, 3, 2, 3, 6, 5, 2, 3, 1, 2, 5, 4, 6, 4, 2, 6, 1, 2, 3, 5, 4, 2, 3, 6, 2, 4, 1, 4, 2, 5, 1, 6, 1, 3, 5, 6, 1, 2, 4, 6, 1, 6, 2, 4, 6, 4, 3, 6, 5, 1, 6, 1, 4, 3, 2, 6, 5, 2, 3, 1, 4, 1, 6, 3, 4, 5, 1, 5, 6, 1, 5, 4, 3, 6, 3, 2, 1, 5, 2, 5, 1, 4, 3, 4, 1, 6, 1, 5, 3, 1, 3, 6, 5, 4, 3, 6, 3, 2, 6, 4, 6, 5, 4, 2, 6, 1, 3, 4, 1, 4, 5, 2, 1, 5, 6, 3, 1, 5, 3, 4, 6, 4, 1, 3, 6, 3, 2, 5, 1, 6, 3, 6, 2, 1, 3, 2, 4, 6, 2, 6, 3, 5, 2, 5, 1, 4, 1, 2, 5, 2, 4, 3, 1, 5, 2, 6, 2, 1, 2, 1, 5, 3, 1, 6, 2, 4, 3, 1, 5, 4, 2, 4, 5, 6, 2, 1, 5, 1, 2, 3, 6, 4, 3, 2, 5, 1, 2, 6, 2, 5, 2, 6, 1, 5, 4, 5, 3, 4, 5, 6, 4, 5, 4, 1, 5, 6, 3, 1, 3, 6, 2, 3, 2, 4, 6, 3, 5, 6, 4, 5, 4, 1, 5, 6, 1, 6, 2, 3, 5, 2, 4, 1, 5, 1, 6, 2, 5, 1, 4, 6, 2, 5, 4, 3, 5, 6, 3, 2, 4, 3, 5, 4, 6, 2, 3, 4, 3, 5, 6, 1, 4, 2, 5, 1, 3, 4, 3, 4, 3, 1, 3, 6, 3, 2, 3, 1, 4, 2, 6, 2, 4, 3, 6, 2, 6, 3, 5, 1, 3, 6, 2, 5, 6, 3, 4, 5, 2, 3, 6, 5, 1, 2, 1, 4, 2, 6, 3, 2, 3, 5, 3, 4, 3, 5, 6, 3, 2, 1, 6, 5, 1, 5, 3, 5, 2, 3, 6, 4, 1, 6, 5, 3, 4, 2, 5, 2, 1, 4, 1, 5, 6, 2, 6, 5, 3, 6, 5, 4, 1, 6, 2, 1, 5, 1, 3, 5, 1, 4, 5, 3, 5, 1, 6, 1, 3, 2, 1, 6, 2, 3, 1, 3, 5, 6, 2, 4, 2, 6, 3, 1, 3, 2, 4, 2, 6, 3, 6, 4, 1, 6, 1, 5, 6, 4, 5, 3, 2, 3, 2, 6, 4, 3, 1, 3, 4, 5, 3, 4, 5, 6, 5, 6, 2, 4, 5, 4, 5, 1, 4, 6, 2, 3, 5, 4, 3, 1, 5, 2, 1, 5, 2, 1, 6, 2, 1, 5, 2, 1, 2, 5, 2, 4, 1, 4, 3, 5, 1, 5, 6, 2, 1, 2, 6, 2, 4, 6, 1, 6, 4, 5, 6, 2, 3, 2, 1, 5, 2, 3, 4, 2, 4, 1, 6, 2, 6, 5, 6, 2, 4, 3, 5, 2, 4, 2, 6, 4, 2, 4, 3, 5, 6, 5, 1, 2, 3, 6, 1, 4, 6, 1, 3, 6, 2, 4, 1, 3, 6, 3, 2, 5, 1, 3, 1, 5, 4, 6, 2, 4, 2, 3, 5, 1, 2, 3, 1, 5, 1, 4, 1, 5, 1, 6, 5, 4, 6, 2, 3, 2, 4, 2, 5, 4, 6, 3, 4, 5, 3, 6, 3, 2, 3, 2, 3, 5, 6, 4, 3, 6, 4, 6, 3, 6, 1, 5, 4, 2, 4, 1, 3, 6, 5, 1, 6, 2, 1, 3, 5, 4, 1, 4, 5, 6, 1, 3, 5, 3, 4, 6, 4, 3, 2, 5, 6, 5, 4, 2, 6, 2, 5, 4, 1, 3, 6, 1, 2, 6, 4, 6, 1, 4, 5, 6, 2, 4, 1, 6, 1, 3, 4, 3, 2, 4, 3, 1, 4, 5, 2, 6, 2, 5, 1, 2, 5, 1, 4, 1, 5, 3, 5, 6, 3, 5, 1, 4, 1, 5, 1, 3, 2, 6, 5, 1, 6, 2, 4, 3, 4, 5, 4, 2, 3, 1, 4, 2, 3, 6, 4, 5, 1, 3, 1, 4, 1, 5, 2, 4, 2, 3, 4, 1, 6, 2, 6, 1, 4, 3, 1, 6, 1, 4, 5, 4, 5, 3, 4, 2, 3, 4, 1, 5, 3, 4, 2, 4, 6, 1, 2, 5, 4, 5, 3, 6, 1, 3, 5, 4]
def tour7 := base7 ++ base7 ++ base7 ++ base7 ++ base7 ++ base7 ++ base7
theorem small7 : Balanced 7 := by
  apply checked (p:=[7, 6, 5, 4, 3, 2, 1]) (l:=tour7) (v:=840)
  decide +kernel

theorem all_sizes (n : Nat) (h : 5≤n) : Balanced n := by
  by_cases a : n=5
  · subst n;exact small5
  by_cases b : n=6
  · subst n;exact small6
  by_cases c : n=7
  · subst n;exact small7
  exact Nat.sub_add_cancel (show 2≤n by omega) ▸ big (n-2) (by omega)
#print axioms all_sizes
end P62

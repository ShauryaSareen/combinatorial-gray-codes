import IngredientB
namespace P62
set_option maxHeartbeats 3000000
abbrev P := List Nat
/-- Recursive insertion coordinates. The head is the 1-based position of
the largest letter and the tail is the permutation after deleting it. -/
def legal : Nat → P → Bool
| 0, [] => true
| n+1, i::p => 1≤i && i≤n+1 && legal n p
| _, _ => false

/-- Adjacency in insertion coordinates. A move either swaps the largest
letter with its neighbour, or occurs entirely before or after it. -/
inductive Swap : Nat → P → P → Nat → Prop where
| across {n x p} : legal n p → 0<x → x≤n → Swap (n+1) (x::p) ((x+1)::p) x
| before {n x p q i} : Swap n p q i → i+1<x → x≤n+1 → Swap (n+1) (x::p) (x::q) i
| after {n x p q i} : Swap n p q i → 1≤x → x≤i → Swap (n+1) (x::p) (x::q) (i+1)
| rev {n p q i} : Swap n p q i → Swap n q p i

variable {n i j k a b x y : Nat} {p q s t u v : P}
theorem insertOK (h : legal n p) (l : 1≤x) (d : x≤n+1) : legal (n+1) (x::p) := by
  simp [legal,l,d,h]
theorem Swap.ok (h : Swap n p q i) : legal n p ∧ legal n q ∧ 1≤i ∧ i<n := by
  induction h with
  | across f _ _ => exact ⟨insertOK f (by omega) (by omega),insertOK f (by omega) (by omega),by omega,by omega⟩
  | before _ _ _ w | after _ _ _ w =>
    exact ⟨insertOK w.1 (by omega) (by omega),insertOK w.2.1 (by omega) (by omega),by omega,by omega⟩
  | rev _ w => exact ⟨w.2.1,w.1,w.2.2⟩

def pt (p x : P) : Int := if p=x then 1 else 0
abbrev Hist := P → Int
/-- Two edge-synchronised walks, excluding the final vertices from the
visit count. Concatenation adds lengths and visit counts. -/
inductive Duo (n : Nat) : P → P → P → P → Nat → Hist → Prop where
| one {p q s t i} : Swap n p s i → Swap n q t i →
    Duo n p q s t 1 (fun z => pt p z+pt q z)
| join {p q s t u v a b f g} : Duo n p q s t a f → Duo n s t u v b g →
    Duo n p q u v (a+b) (fun z => f z+g z)

variable {f g : Hist}
theorem Duo.change (h : Duo n p q s t a f) (l : a=b)
    (e : ∀ z, legal n z → f z = g z) : ∃ w, Duo n p q s t b w ∧ ∀ z, legal n z → w z=g z :=
  ⟨f,l ▸ h,e⟩

def side (n : Nat) (b : Bool) := if b then n+1 else 1
def advance (b : Bool) (k : Nat) := if k%2=0 then b else !b
theorem advance_add (b : Bool) (x y : Nat) : advance (advance b x) y=advance b (x+y) := by
  unfold advance;split <;> split <;> split <;> simp <;> omega

theorem sweepRight {x : Nat} (h : Swap n p s i) (d : Swap n q t i) (l : 1≤x) (e : x≤n+1) :
    ∃ w, Duo (n+1) (x::p) (x::q) ((n+1)::s) ((n+1)::t) (n+2-x) w ∧
      ∀ y z, w (y::z)=if x≤y ∧ y≤n+1 then pt p z+pt q z else 0 := by
  by_cases u : x=n+1
  · subst x
    have a := h.ok
    rw [show n+2-(n+1)=1 by omega]
    refine ⟨_,.one (.before h (by omega) (by omega)) (.before d (by omega) (by omega)),?_⟩
    intro y z
    by_cases r : y=n+1
    · subst y;simp [pt]
    simp [pt,Ne.symm r,show ¬(n+1≤y ∧ y≤n+1) by omega]
  obtain ⟨w,b,v⟩ := sweepRight (x:=x+1) h d (by omega) (by omega)
  rw [show n+2-x=1+(n+2-(x+1)) by omega]
  refine ⟨_,(Duo.one (.across h.ok.1 l (by omega)) (.across d.ok.1 l (by omega))).join b,?_⟩
  intro y z
  rw [v]
  by_cases r : x=y
  · subst y;simp [pt,e,show ¬x+1≤x by omega]
  simp only [pt,List.cons.injEq,r,false_and,if_false,Int.zero_add]
  split <;> split <;> first | rfl | omega
termination_by n+1-x
decreasing_by omega

theorem sweepLeft (h : Swap n p s i) (d : Swap n q t i) (l : 1≤x) (e : x≤n+1) :
    ∃ w, Duo (n+1) (x::p) (x::q) (1::s) (1::t) x w ∧
      ∀ y z, w (y::z)=if 1≤y ∧ y≤x then pt p z+pt q z else 0 := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases u : x=0
    · subst x
      refine ⟨_,.one (.after h (by omega) h.ok.2.2.1) (.after d (by omega) d.ok.2.2.1),?_⟩
      intro y z
      by_cases r : y=1
      · subst y;simp [pt]
      simp [pt,Ne.symm r,show ¬(1≤y ∧ y≤1) by omega]
    obtain ⟨w,b,v⟩ := ih (by omega) (by omega)
    have a := (Duo.one (Swap.across (x:=x) h.ok.1 (by omega) (by omega)).rev
      (Swap.across (x:=x) d.ok.1 (by omega) (by omega)).rev).join b
    rw [Nat.add_comm 1 x] at a
    refine ⟨_,a,?_⟩
    intro y z;rw [v]
    by_cases r : x+1=y
    · subst y;simp [pt,show ¬x+1≤x by omega]
    simp only [pt,List.cons.injEq,r,false_and,if_false,Int.zero_add]
    split <;> split <;> first | rfl | omega

theorem Duo.lift (h : Duo n p q s t k f) (B : Bool) :
    ∃ w, Duo (n+1) (side n B::p) (side n B::q)
      (side n (advance B k)::s) (side n (advance B k)::t) (k*(n+1)) w ∧
      ∀ y z, 1≤y → y≤n+1 → w (y::z)=f z := by
  induction h generalizing B with
  | one a b =>
    rw [Nat.one_mul]
    cases B
    · obtain ⟨w,d,e⟩ := sweepRight a b (x:=1) (by omega) (by omega)
      rw [show n+2-1=n+1 by omega] at d
      exact ⟨_,d,fun y z l u => (e y z).trans (if_pos ⟨l,u⟩)⟩
    obtain ⟨w,d,e⟩ := sweepLeft a b (x:=n+1) (by omega) (by omega)
    exact ⟨_,d,fun y z l u => (e y z).trans (if_pos ⟨l,u⟩)⟩
  | @join _ _ _ _ _ _ a b _ _ _ _ ih jh =>
    obtain ⟨w,d,e⟩ := ih B
    obtain ⟨v,g,z⟩ := jh (advance B a)
    rw [←advance_add,Nat.add_mul]
    exact ⟨_,d.join g,fun y x l u => by rw [e y x l u,z y x l u]⟩

import Connect
import Multiplicity
namespace Flux
variable {V : Type}
def unsigned (p : V → Int) : List (Cell V) → Int
| [] => 0
| ((a,b),t)::l => t * (p a + p b) + unsigned p l

/-- Signed alternating path of odd length, with arbitrary detours for each negative edge. -/
inductive Correction (E : V → V → Prop) (t : Int) : V → V → List (Cell V) → Prop where
| last {x y} : E x y → Correction E t x y [((x,y),t)]
| extend {x a b y u v l} : E x a → E a u → E u v → E v b → Correction E t b y l →
    Correction E t x y (((x,a),t)::((a,u),-t)::((u,v),t)::((v,b),-t)::l)

theorem telescope {E : V → V → Prop} {t : Int} {x y : V} {L : List (Cell V)}
    (h : Correction E t x y L) :
    (∀ e ∈ L, E e.1.1 e.1.2) ∧ ∀ p, unsigned p L = t*(p x + p y) := by
  induction h with
  | last g =>
    exact ⟨by simp [g],fun p => by simp [unsigned]⟩
  | extend g a b c _ ih =>
    constructor
    · intro e m
      simp at m
      rcases m with rfl|rfl|rfl|rfl|m
      · exact g
      · exact a
      · exact b
      · exact c
      · exact ih.1 e m
    · intro p
      simp only [unsigned,ih.2 p,Int.neg_mul,Int.mul_add]
      omega

theorem unsigned_append (p : V → Int) (l k : List (Cell V)) :
    unsigned p (l++k) = unsigned p l + unsigned p k := by
  induction l with
  | nil => simp [unsigned]
  | cons e l ih => simp [unsigned,ih,Int.add_assoc]

inductive Expansion (E : V → V → Prop) : List (Cell V) → List (Cell V) → Prop where
| nil : Expansion E [] []
| cons {x y t l k m} : Correction E t x y l → Expansion E k m →
    Expansion E (((x,y),t)::k) (l++m)

theorem expansion {E : V → V → Prop} {K L : List (Cell V)} (h : Expansion E K L) (p : V → Int) :
    unsigned p L = unsigned p K := by
  induction h with
  | nil => rfl
  | cons c _ ih => rw [unsigned_append, (telescope c).2,ih,unsigned]

/-- Integer version of the capacity split. For the two alternative detours,
the allowed totals on their two sides are A,B and C,D. -/
theorem capacitySplit {A B C D t : Nat}
    (ok : t ≤ min A B + min C D) :
    ∃ u v, u+v=t ∧ u≤A ∧ u≤B ∧ v≤C ∧ v≤D := by
  refine ⟨min t (min A B),t-min t (min A B),?_⟩
  omega

theorem totalAppend (p : V → Int) (A B : List V) :
    total p (A++B) = total p A + total p B := by
  induction A with
  | nil => simp [total]
  | cons a A ih => simp [total,ih,Int.add_assoc]

theorem signedDemand {A B : List V} {L : List (Cell V)} {D : Int}
    (ns : (A++B).Nodup)
    (bip : ∀ e ∈ strip L, e.1 ∈ A ∧ e.2 ∈ B)
    (deg : ∀ p, unsigned p L = D * (2 * total p (A++B))) : Demand A B D L := by
  classical
  intro p
  let q (v : V) := if v ∈ A then p v else -p v
  have s : ∀ l : List (Cell V), l ⊆ L → cost p l = unsigned q l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons e l ih =>
      intro sub
      obtain ⟨⟨x,y⟩,w⟩ := e
      have m := bip (x,y) (List.mem_map_of_mem (f:=Prod.fst) (sub List.mem_cons_self))
      have a : x ∈ A := m.1
      have b : y ∉ A := fun i => (List.nodup_append.mp ns).2.2 y i y m.2 rfl
      rw [cost,unsigned,ih (fun z h => sub (List.mem_cons_of_mem _ h))]
      simp [q,a,b,Int.sub_eq_add_neg]
  have a : ∀ l : List V, l ⊆ A → total q l = total p l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons x l ih =>
      intro sub
      rw [total,total,ih (fun z h => sub (List.mem_cons_of_mem _ h))]
      simp [q,sub List.mem_cons_self]
  have b : ∀ l : List V, l ⊆ B → total q l = -total p l := by
    intro l
    induction l with
    | nil => simp [total]
    | cons x l ih =>
      intro sub
      have m : x ∉ A := fun g => (List.nodup_append.mp ns).2.2 x g x (sub List.mem_cons_self) rfl
      rw [total,total,ih (fun z h => sub (List.mem_cons_of_mem _ h))]
      simp [q,m];omega
  rw [s _ (List.Subset.refl _),deg,totalAppend,a _ (List.Subset.refl _),b _ (List.Subset.refl _)]
  simp [Int.sub_eq_add_neg]
end Flux

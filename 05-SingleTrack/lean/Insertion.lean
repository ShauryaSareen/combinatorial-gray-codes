import Root
import Normalized

/-! A directed insertion into a lifted edge may occupy the closing edge.
    The stock is an unordered list of canonical keys, not the final visit order. -/
namespace PrimeTracks
open Gray06D Gray06E Gray06F
abbrev Point := Nat × Nat
def word (n : Nat) (x : Point) := rol n x.1 x.2

def short (n : Nat) (L : List Point) := ∀ x ∈ L, x.2<n

def finish (n a : Nat) (x : Point) := rol n (word n x) a

/-- A root walk followed by any number of local endpoint-preserving insertions. -/
inductive Plan (n a : Nat) (x : Point) : List Point → List Nat → Prop where
| root (L : List Point)
    (valid : short n (x::L))
    (walk : Walk (word n x :: (L.map (word n) ++ [finish n a x]))) :
    Plan n a x L ((x::L).map Prod.fst)
| insert {A B stock}
    (old : Plan n a x (A++B) stock)
    (D : List Point) (valid : short n D)
    (path : Walk (((x::A).map (word n)).getLastD 0 ::
      (D.map (word n) ++ [(B.map (word n)).headD (finish n a x)]))) :
    Plan n a x (A++D++B) (stock ++ D.map Prod.fst)

theorem replace {u f : Nat} {A B D : List Nat}
    (old : Walk (u::(A++B++[f])))
    (path : Walk ((u::A).getLastD 0 :: (D++[B.headD f]))) :
    Walk (u::(A++D++B++[f])) := by
  induction A generalizing u with
  | nil =>
    cases B with
    | nil => simpa using path
    | cons b B =>
      have h : Walk ((u::D)++[b]) := by simpa using path
      have g : Walk (b::(B++[f])) := (walk_cons.mp old).2
      simpa using walk_join h g
  | cons y A ih =>
    have e : (u::y::A).getLastD 0 = (y::A).getLastD 0 := by simp
    rw [e] at path
    obtain ⟨w,h⟩ := walk_cons.mp old
    exact walk_cons.mpr ⟨w,ih h path⟩

variable {n p k a : Nat} {x : Point} {L stock}
theorem checked (h : Plan n a x L stock) :
    short n (x::L) ∧ ((x::L).map Prod.fst).Perm stock ∧
    Walk (word n x :: (L.map (word n) ++ [finish n a x])) := by
  induction h with
  | root _ v w => exact ⟨v,List.Perm.refl _,w⟩
  | @insert A B S old D valid path ih =>
    obtain ⟨v,perm,w⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro y hy
      simp only [List.mem_cons,List.mem_append] at hy
      rcases hy with rfl | (hy | hy) | hy
      · exact v _ (by simp)
      · exact v _ (by simp [hy])
      · exact valid _ hy
      exact v _ (by simp [hy])
    · simp only [List.map_cons,List.map_append,List.append_assoc] at perm ⊢
      have e := (List.perm_append_comm (l₁:=D.map Prod.fst) (l₂:=B.map Prod.fst)).append_left
        (x.1::A.map Prod.fst)
      have u := perm.append_right (D.map Prod.fst)
      simp only [List.cons_append,List.append_assoc] at e u
      exact e.trans u
    · simp only [List.map_append,List.map_cons] at w path ⊢
      exact replace w path

theorem project (n) (B : List Point) :
    aligned (ring n) (B.map Prod.fst) (B.map Prod.snd) = B.map (word n) := by
  induction B with
  | nil => rfl
  | cons v B ih =>
    simp only [aligned,List.map_cons,List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    rfl

theorem plan_lift (h : Plan n a x L stock) :
    ∃ T, T.Perm stock ∧ T≠[] ∧ Lift (ring n) T a := by
  obtain ⟨v,s,w⟩ := checked h
  refine ⟨_,s,by simp, (x::L).map Prod.snd,by simp,?_,?_⟩
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact v y hy
  rw [closed,project]
  exact w

def Tour (n a : Nat) :=
  ∃ T, T.Perm (representatives (ring n) (free (ring n))) ∧ T≠[] ∧ Lift (ring n) T a

theorem fromPlan (h : Plan n a x L stock)
    (cover : stock.Perm (representatives (ring n) (free (ring n)))) : Tour n a := by
  obtain ⟨T,s,b,w⟩ := plan_lift h
  exact ⟨T,s.trans cover,b,w⟩

theorem nineTours {a} (ha : a<9) : Tour 9 a :=
  ⟨q9,q9_correct.1,by simp [q9],q9_correct.2 a ha⟩

theorem optimum_of_one (hp : PrimeDiv p) (po : p%2=1)
    (h : Tour (p^k*p) 1) : Optimum (p^k*p) (2^(p^k*p)-2^(p^k)) := by
  obtain ⟨T,s,b,w⟩ := h
  have l := hp.1
  exact fromTour hp po (Nat.lt_of_lt_of_le l
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))) (Nat.coprime_one_left _) s b w

end PrimeTracks
#print axioms PrimeTracks.fromPlan
#print axioms PrimeTracks.nineTours
#print axioms PrimeTracks.optimum_of_one

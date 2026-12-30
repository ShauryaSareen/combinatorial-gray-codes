import Hit
import Finite
namespace Line.Sample
open Finite

def UniqueFactors (b N : Nat) (w : W) :=
  ∀ i, i ≤ N → ∀ j, j ≤ N → factor b w i = factor b w j → i=j
def Occ (b N : Nat) (w u : W) := ∃ i, i ≤ N ∧ factor b w i = u
def Fav (b N r : Nat) (w u : W) := ∃ i, i ≤ N ∧ (i%(r+1)=0 ∨ i=N) ∧ factor b w i = u

theorem hitsPerRow {b N : Nat} {w : W} {A : List W}
    (nd : A.Nodup) (inc : ∀ i, i ≤ N → factor b w i ∈ A)
    (u : UniqueFactors b N w) :
    cnt A (Occ b N w) = N+1 := by
  let D := (List.range (N+1)).map (factor b w)
  have a : D.Nodup := image_nd List.nodup_range (by
    intro i hi j hj
    simp at hi hj
    exact u i (by omega) j (by omega))
  have len : D.length=N+1 := by simp [D]
  apply Nat.le_antisymm
  · rw [←len]
    apply le_of_subset (distinct nd _)
    intro x hx
    obtain ⟨_,i,hi,rfl⟩ := (kept _ _ _).mp hx
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  · rw [←len]
    apply le_of_subset a
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp at hi
    exact (kept _ _ _).mpr ⟨inc _ (by omega),i,by omega,rfl⟩

theorem favPerRow {b N r : Nat} {w : W} {A : List W} (nd : A.Nodup) :
    cnt A (Fav b N r w) ≤ N/(r+1)+2 := by
  let D := factor b w N :: (List.range (N/(r+1)+1)).map (fun i => factor b w ((r+1)*i))
  have len : D.length=N/(r+1)+2 := by simp [D]
  rw [←len]
  apply le_of_subset (distinct nd _)
  intro x hx
  obtain ⟨_,i,hi,h,rfl⟩ := (kept _ _ _).mp hx
  rcases h with e|rfl
  · have a := Nat.div_le_div_right (c:=r+1) hi
    have z := Nat.mod_add_div i (r+1)
    rw [e,Nat.zero_add] at z
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i/(r+1), List.mem_range.mpr (by omega),
      congrArg (factor b w) z⟩)
  · exact .head _

theorem greedyStep {b N : Nat} (r : Nat) (L A : List W) (ne : 0<L.length)
    (nd : A.Nodup) (inc : ∀ w ∈ L, ∀ i, i ≤ N → factor b w i ∈ A)
    (un : ∀ w ∈ L, UniqueFactors b N w) :
    ∃ u ∈ A, 0 < cnt L (fun w => Occ b N w u) ∧
    (N+1)*cnt L (fun w => Fav b N r w u) ≤
      (N/(r+1)+2)*cnt L (fun w => Occ b N w u) := by
  have a : total A (fun u => cnt L (fun w => Occ b N w u)) = L.length*(N+1) := by
    rw [←interchange L A (Occ b N)]
    exact sum_eq _ (fun w hw => hitsPerRow nd (inc w hw) (un w hw))
  apply ratio
  · rw [a,←interchange L A (Fav b N r)]
    have h := sum_le (L:=L) (f:=fun w => cnt A (Fav b N r w))
      (N/(r+1)+2) (fun _ _ => favPerRow nd)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by grind))
  · rw [a]
    exact Nat.mul_pos ne (by omega)

def bump (u : W) (k : W → Nat) (x : W) := if x=u then 0 else k x+1

theorem atTop {b N r : Nat} {w u : W} {k : W → Nat}
    (h : Occ b N w u) (sel : selected b N r (bump u k) w) : Fav b N r w u := by
  obtain ⟨j,e,rfl⟩ := h
  obtain ⟨i,⟨le,h⟩,a⟩ := sel
  have x := h j e
  refine ⟨i,le,a,?_⟩
  apply Classical.byContradiction
  intro n
  simp [bump,n] at x

theorem untouched {b N r : Nat} {w u : W} {k : W → Nat}
    (h : ¬Occ b N w u) (sel : selected b N r (bump u k) w) : selected b N r k w := by
  obtain ⟨i,⟨le,h1⟩,a⟩ := sel
  refine ⟨i,⟨le,?_⟩,a⟩
  intro j e
  have g (a : Nat) (ha : a≤N) : factor b w a ≠ u := fun eq => h ⟨a,ha,eq⟩
  simpa [bump,g i le,g j e] using h1 j e

/-- Derandomise the ordering. At each step a factor has no higher
selected-to-incident ratio than the entire remaining incidence matrix. -/
theorem greedy {b N : Nat} (r : Nat) (L A : List W)
    (nd : A.Nodup) (inc : ∀ w ∈ L, ∀ i, i ≤ N → factor b w i ∈ A)
    (un : ∀ w ∈ L, UniqueFactors b N w) :
    ∃ key : W → Nat, (N+1)*cnt L (selected b N r key) ≤ (N/(r+1)+2)*L.length := by
  suffices p : ∀ n, ∀ D : List W, D.length=n → (∀ w ∈ D, w ∈ L) →
      ∃ key : W → Nat, (N+1)*cnt D (selected b N r key) ≤ (N/(r+1)+2)*D.length by
    exact p _ L rfl (fun _ e => e)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D dn sub
    by_cases e : 0<D.length
    · obtain ⟨u,_,pos,h⟩ := greedyStep (b:=b) (N:=N) r D A e nd
        (fun w hw => inc w (sub w hw)) (fun w hw => un w (sub w hw))
      let left := fun w => ¬Occ b N w u
      let D' := keep D left
      have ls : cnt D (fun w => Occ b N w u) + D'.length = D.length :=
        Finite.split D _
      obtain ⟨k,g⟩ := ih D'.length (by omega) D' rfl
        (fun w hw => sub w ((kept _ _ _).mp hw).1)
      refine ⟨bump u k,?_⟩
      have f : cnt D (selected b N r (bump u k)) ≤
          cnt D (fun w => Fav b N r w u) + cnt D' (selected b N r k) := by
        unfold D'
        rw [reduce]
        apply union
        intro w _ hw
        by_cases x : Occ b N w u
        · exact .inl (atTop x hw)
        · exact .inr ⟨x,untouched x hw⟩
      have a := Nat.mul_le_mul_left (N+1) f
      rw [Nat.mul_add] at a
      have d := congrArg (fun x => (N/(r+1)+2)*x) ls
      dsimp only at d
      rw [Nat.mul_add (N/(r+1)+2)] at d
      omega
    · have hh := List.length_eq_zero_iff.mp (show D.length=0 by omega)
      subst D
      exact ⟨fun _ => 0,by simp⟩
end Line.Sample
#print axioms Line.Sample.greedy

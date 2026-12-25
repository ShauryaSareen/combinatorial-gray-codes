import Insertion
/-! Hamilton paths within the Boolean faces used by the initial circuit. -/
namespace LocalCube
open DD
variable {I J : List Nat} {x y u v : W} {i n : Nat} {A B : List W}

def Face (I : List Nat) (x z : W) := ∀ j, j∉I → z j=x j

def change (i : Nat) (x : W) : W := fun j => if j=i then !x j else x j

inductive Trail (n : Nat) : W → List W → W → Prop where
| single (x) : Trail n x [x] x
| step {x y z T} : Edge x y n → Trail n y T z → Trail n x (x::T) z

def Segment (n : Nat) (I : List Nat) (x y : W) (T : List W) :=
  Trail n x T y ∧ T.Nodup ∧ (∀ w, w∈T ↔ Face I x w)

theorem head (t : Trail n x A y) : x∈A := by cases t <;> simp
theorem link (t : Trail n x A u) (h : Edge u v n) (s : Trail n v B y) :
    Trail n x (A++B) y := by
  induction t with
  | single => exact .step h s
  | step e _ ih => exact .step e (ih h)

theorem flip (lt : i<n) (x : W) : Edge x (change i x) n :=
  ⟨i,lt,by simp [change],fun j _ ne => by simp [change,ne]⟩

theorem same (e : Face I x y) : Face I y x := fun _ h => (e _ h).symm
theorem combine (e : Face I x y) (g : Face I y v) : Face I x v :=
  fun j h => (g j h).trans (e j h)
theorem swap_origin (e : Face I x y) (g : Segment n I x v A) :
    ∀ w, w∈A ↔ Face I y w :=
  fun w => (g.2.2 w).trans ⟨combine (same e),combine e⟩

theorem merge (_hi : i∈I) (nd : I.Nodup) (diff : x i≠y i) (eq : Face I x y)
    (a : Segment n (I.erase i) x u A)
    (b : Segment n (I.erase i) v y B)
    (edge : Edge u v n) : Segment n I x y (A++B) := by
  have ym : y∈B := by
    have t := b.1
    clear b edge eq diff
    induction t with
    | single => simp
    | step _ _ ih => exact List.mem_cons_of_mem _ ih
  have b' := swap_origin ((b.2.2 y).mp ym) b
  have no := nd.not_mem_erase (a:=i)
  refine ⟨link a.1 edge b.1,List.nodup_append.mpr ⟨a.2.1,b.2.1,?_⟩,?_⟩
  · intro r hr t ht e
    subst t
    exact diff ((((a.2.2 r).mp hr) i no).symm.trans (((b' r).mp ht) i no))
  intro w
  rw [List.mem_append,a.2.2,b']
  constructor
  · rintro (h|h) j hj
    · exact h j (fun g => hj (List.mem_of_mem_erase g))
    exact (h j (fun g => hj (List.mem_of_mem_erase g))).trans (eq j hj)
  intro h
  by_cases c : w i=x i
  · left
    intro j hj
    by_cases e : j=i
    · exact e.symm ▸ c
    exact h j (fun u => hj ((List.mem_erase_of_ne e).mpr u))
  right
  intro j hj
  by_cases e : j=i
  · subst j
    revert c diff
    cases w i <;> cases x i <;> cases y i <;> decide
  have l : j∉I := fun u => hj ((List.mem_erase_of_ne e).mpr u)
  exact (h j l).trans (eq j l).symm

theorem lace (I : List Nat) (x y : W) (nd : I.Nodup) (bound : ∀ i∈I, i<n)
    (f : Face I x y) (par : P x n ≠ P y n) : ∃ T, Segment n I x y T := by
  suffices ∀ k, I.length=k → ∃ T, Segment n I x y T from this _ rfl
  intro k
  induction k using Nat.strongRecOn generalizing I x y with
  | ind k ih =>
    intro l
    have ex : ∃ i, i∈I ∧ x i≠y i := by
      apply Classical.byContradiction;intro e
      have u : x=y := by
        funext i
        by_cases hi : i∈I
        · exact Classical.byContradiction (fun z => e ⟨i,hi,z⟩)
        exact (f i hi).symm
      exact par (by rw [u])
    obtain ⟨i,hi,ne⟩ := ex
    have il := bound i hi
    let J := I.erase i
    have jl : J.length<k := by
      have h : I≠[] := fun g => by rw [g] at hi;contradiction
      have t : 0<I.length := by cases I <;> simp at h ⊢
      unfold J
      rw [List.length_erase_of_mem hi];omega
    have aux : ∀ x, Segment n [] x x [x] := by
      intro w
      refine ⟨.single _,by simp,?_⟩
      intro z
      rw [List.mem_singleton]
      exact ⟨by rintro rfl i _;rfl,fun g => funext (fun i => g i (by simp))⟩
    by_cases e : J=[]
    · have h : Edge x y n := by
        refine ⟨i,il,ne,?_⟩
        intro j _ b
        exact (f j (fun g => by
          have t : j∈J := (List.mem_erase_of_ne b).mpr g
          rw [e] at t;contradiction)).symm
      exact ⟨_,merge hi nd ne f (by change Segment n J x x [x];rw [e];apply aux)
        (by change Segment n J y y [y];rw [e];apply aux) h⟩
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil J e
    have je : i≠j := by rintro rfl;exact nd.not_mem_erase hj
    have t := bound j (List.mem_of_mem_erase hj)
    let u := change j x
    let v := change i u
    have jnd : J.Nodup := nd.erase _
    have jb : ∀ l∈J,l<n := fun _ g => bound _ (List.mem_of_mem_erase g)
    have au : Face J x u := by
      intro b hb
      have ne : b≠j := fun g => hb (g.symm ▸ hj)
      simp [u,change,ne]
    have pu := RowPair.flip_parity (flip t x)
    have uv := flip il u
    have pv := RowPair.flip_parity uv
    have vpar : P v n≠P y n := by
      change P x n≠P u n at pu
      change P u n≠P v n at pv
      revert pu pv par
      cases P x n <;> cases P y n <;> cases P u n <;> cases P v n <;> decide
    have vy : Face J v y := by
      intro b hb
      by_cases c : b=i
      · subst b
        simp only [v,u,change,if_neg je]
        revert ne
        cases x i <;> cases y i <;> decide
      rw [f b (fun g => hb ((List.mem_erase_of_ne c).mpr g))]
      rw [show v b=u b by simp [v,change,c],au b hb]
    obtain ⟨A,a⟩ := ih J.length jl J x u jnd jb au pu rfl
    obtain ⟨B,b⟩ := ih J.length jl J v y jnd jb vy vpar rfl
    exact ⟨_,merge hi nd ne f a b uv⟩
end LocalCube
#print axioms LocalCube.lace

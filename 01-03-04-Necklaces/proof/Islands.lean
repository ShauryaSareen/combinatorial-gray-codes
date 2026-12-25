import Universal
open DD Flux Merge
namespace Universal
open Classical
variable {V : Type} {A B : List V} {F T H : List (Arc V)} {G : V → V → Prop}
  {q S : V → Prop}

def Preserves (S : V → Prop) (F T : List (Arc V)) : Prop :=
  ∀ x y, S x → S y → Tied F (x,y) → Tied T (x,y)

theorem monotone (e : Preserves S F T) (i : Inside S H) :
    Preserves S (H++F) (H++T) ∧ rk (H++T)+rk F≤rk (H++F)+rk T := by
  induction H with
  | nil => exact ⟨e,Nat.le_of_eq (Nat.add_comm _ _)⟩
  | cons a H ih =>
    obtain ⟨a,b⟩ := a
    obtain ⟨ha,hb⟩ := i _ List.mem_cons_self
    obtain ⟨p,w⟩ := ih (fun _ m => i _ (List.mem_cons_of_mem _ m))
    simp only [List.cons_append]
    constructor
    · intro c d hc hd
      rw [stepTie,stepTie]
      exact Or.imp (p _ _ hc hd) (Or.imp (And.imp (p _ _ hc ha) (p _ _ hb hd))
        (And.imp (p _ _ hc hb) (p _ _ ha hd)))
    rw [rk,rk]
    have := p _ _ ha hb
    split <;> split <;> first | omega | contradiction | grind

theorem rk_le (p : ∀ e∈F,Tied T e) : rk F≤rk T := by
  have u := rkMono (List.subset_append_left F T)
  rwa [rkZero p] at u

def Shore (L : List V) (q : V → Prop) (v : V) := v∈L ∧ ¬q v
def Isolated (L : List V) (q : V → Prop) (T : List (Arc V)) (v : V) :=
  v∈L ∧ ∀ w, Shore L q w → ¬Tied T (v,w)

theorem outside (opt : Extremal A B G F q) (t : Cover A B G T)
    (cross : ∃ x∈A++B,q x ∧ ∃ y,Shore (A++B) q y ∧ Tied T (x,y)) :
    ¬Peak A B G T ∨ ∀ x,¬Isolated (A++B) q T x := by
  by_cases g : Peak A B G T
  · right
    obtain ⟨a,ma,qa,b,sb,ab⟩ := cross
    rintro x ⟨mx,d⟩
    let p := fun y => Tied T (x,y) ∧ y∈A++B
    have h (y) (u : p y) : q y := Classical.byContradiction fun v => d y ⟨u.2,v⟩ u.1
    have miss : ¬p a := fun u => d _ sb (transTie u.1 ab)
    have c : Closed p T := by
      intro e m
      have b := t.ends m
      exact ⟨fun u => ⟨transTie u.1 (tiedMem m),b.2⟩,fun u => ⟨transTie u.1 (revTie (tiedMem m)),b.1⟩⟩
    exact Nat.not_le_of_lt (lessMass h ma qa miss)
      (opt.2.2.2 T p g c ⟨x,mx,tieSelf x T,mx⟩)
  exact .inl g

/-- If a reconfiguration leaves the old exterior components connected internally
and attaches even one vertex of a shortest optimal component to the exterior,
it must leave at least two mutually disconnected islands inside that component. -/
theorem twoIslands (opt : Extremal A B G F q) (t : Cover A B G T)
    (keep : Preserves (Shore (A++B) q) F T)
    (cross : ∃ x∈A++B,q x ∧ ∃ y,Shore (A++B) q y ∧ Tied T (x,y)) :
    ∃ u v, Isolated (A++B) q T u ∧ Isolated (A++B) q T v ∧ ¬Tied T (u,v) := by
  have ex := outside opt t cross
  obtain ⟨a,ma,qa,b,sb,ab⟩ := cross
  let L := A++B
  let H : List (Arc V) := (L.filter fun x => decide (¬q x)).map fun x => (x,b)
  have ih : Inside (Shore L q) H := by
    intro e m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    exact ⟨⟨(List.mem_filter.mp u).1,of_decide_eq_true (List.mem_filter.mp u).2⟩,sb⟩
  have link (x) (m : Shore L q x) : Tied (H++T) (x,b) := by
    have u : (x,b)∈H := List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨m.1,decide_eq_true m.2⟩,rfl⟩
    exact tiedMem (List.mem_append.mpr (.inl u))
  have outsideLink (x) (mx : x∈L) (no : ¬Isolated L q T x) : Tied (H++T) (x,b) := by
    apply Classical.byContradiction;intro z
    exact no ⟨mx,fun y my d => z (transTie (tiedMono d (List.subset_append_right _ _)) (link y my))⟩
  have stepUp : rk ((a,b)::(H++F))=rk (H++F)+1 := by
    have cq : Closed q (H++F) := by
      intro e m
      rcases List.mem_append.mp m with j|j
      · exact iff_of_false (ih _ j).1.2 (ih _ j).2.2
      exact opt.2.1 e j
    rw [rk,if_neg (fun d => sb.2 ((d _ cq).mp qa))]
  have inList (e) (m : e∈(a,b)::(H++F)) : e.1∈L ∧ e.2∈L := by
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨ma,sb.1⟩
    rcases List.mem_append.mp m with j|j
    · exact ⟨(ih _ j).1.1,(ih _ j).2.1⟩
    exact opt.1.1.ends j
  have bind (K : List (Arc V)) (z : ∀ x∈L,Tied K (x,b)) : rk (H++F)+1≤rk K := by
    rw [←stepUp]
    apply rk_le
    intro e m
    have u := inList e m
    exact transTie (z _ u.1) (revTie (z _ u.2))
  have bound := (monotone keep ih).2
  have optRank := opt.1.2 _ t
  obtain ⟨u,hu⟩ : ∃ u,Isolated L q T u := by
    apply Classical.byContradiction;intro bad
    have := bind (H++T) (fun x m => outsideLink x m (fun d => bad ⟨x,d⟩))
    omega
  apply Classical.byContradiction
  intro bad
  have le := bind ((u,b)::(H++T)) (by
    intro x m
    by_cases j : Isolated L q T x
    · have d : Tied T (x,u) := Classical.byContradiction fun w => bad ⟨x,u,j,hu,w⟩
      exact transTie (tiedExtra (tiedMono d (List.subset_append_right _ _))) (tiedMem List.mem_cons_self)
    exact tiedExtra (outsideLink _ m j))
  have bd : rk ((u,b)::(H++T)) ≤ rk (H++T)+1 := by rw [rk];split <;> omega
  have pt : Peak A B G T := ⟨t,fun R c => Nat.le_trans (opt.1.2 R c) (by omega)⟩
  exact (ex.resolve_left (fun h => h pt)) u hu
end Universal
#print axioms Universal.twoIslands

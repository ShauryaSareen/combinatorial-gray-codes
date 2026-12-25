import Lace

/-! A Hamilton path in an i-face expands to a cycle containing every
    i-edge and one prescribed transverse edge. -/
namespace LocalCube
open DD
variable {I : List Nat} {x y z u v : W} {i j n : Nat} {A : List W}

def first (n i : Nat) (c : Bool) (z : W) := if P z n=c then z else change i z
def last (n i : Nat) (c : Bool) (z : W) := if P z n=c then change i z else z
def twins (n i : Nat) (c : Bool) (z : W) := [first n i c z,last n i c z]
def Occurs (x y : W) (A : List W) := ∃ L R, A=L++x::y::R
def Across (x y : W) (A : List W) := Occurs x y A ∨ Occurs y x A

theorem back (e : Edge x y n) : Edge y x n := by
  obtain ⟨k,h,ne,v⟩ := e
  exact ⟨k,h,ne.symm,fun i a b => (v i a b).symm⟩

theorem change_twice (i) (x : W) : change i (change i x)=x := by
  funext j;by_cases h : j=i <;> simp [change,h]

theorem parallel (e : Edge x y n) (i) : Edge (change i x) (change i y) n := by
  obtain ⟨k,h,ne,v⟩ := e
  refine ⟨k,h,?_,?_⟩
  · by_cases w : k=i <;> simp only [change,w,if_true,if_false] <;> simp_all
  intro r a b
  simp only [change,v r a b]

theorem along (l : i<n) (x : W) (c : Bool) : Edge (first n i c x) (last n i c x) n := by
  unfold first last
  split
  · exact flip l x
  exact back (flip l x)

theorem between (e : Edge x y n) (i) (c : Bool) : Edge (last n i c x) (first n i c y) n := by
  have h := RowPair.flip_parity e
  unfold last first
  by_cases a : P x n=c
  · rw [if_pos a,if_neg (fun u => h (a.trans u.symm))]
    exact parallel e i
  have b : P y n=c := by
    revert a h
    cases c <;> cases P x n <;> cases P y n <;> decide
  rw [if_neg a,if_pos b];exact e

theorem trace (h : Trail n x A y) (l : i<n) (c : Bool) :
    Trail n (first n i c x) (A.flatMap (twins n i c)) (last n i c y) := by
  induction h with
  | single x => exact .step (along l x c) (.single _)
  | step e _ ih => exact .step (along l _ c) (.step (between e i c) ih)

theorem twin_iff (n i) (c) (x z) : z∈twins n i c x ↔ z=x ∨ z=change i x := by
  unfold twins first last
  split <;> simp [or_comm]

theorem twin_edge (a : x∈A) (n i) (c) : Across x (change i x) (A.flatMap (twins n i c)) := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem a
  rw [List.flatMap_append,List.flatMap_cons]
  by_cases e : P x n=c
  · exact .inl ⟨L.flatMap (twins n i c),R.flatMap (twins n i c),by
      simp only [twins,first,last,if_pos e,List.cons_append,List.nil_append]⟩
  exact .inr ⟨L.flatMap (twins n i c),R.flatMap (twins n i c),by
    simp only [twins,first,last,if_neg e,List.cons_append,List.nil_append]⟩

def down (i : Nat) (x z : W) := if z i=x i then z else change i z

theorem project (h : y i=x i) (u : z∈twins n i c y) : down i x z=y := by
  rcases (twin_iff _ _ _ _ _).mp u with rfl|rfl
  · exact if_pos h
  have e : change i y i ≠ x i := by simp [change,h]
  rw [down,if_neg e,change_twice]

theorem extend (h : Segment n (I.erase i) x y A) (nd : I.Nodup) (hi : i∈I)
    (il : i<n) (par : P x n≠P y n) :
    ∃ B, Segment n I x y B ∧ ∀ z, Face I x z → Across z (change i z) B := by
  let c := P x n
  let T := twins n i c
  have no := nd.not_mem_erase (a:=i)
  have cov (z) (f : Face I x z) : down i x z ∈ A := by
    apply (h.2.2 _).mpr
    intro k hk
    by_cases b : k=i
    · subst k; unfold down change
      cases e : x i <;> cases g : z i <;> simp [g]
    have w := f k (fun v => hk ((List.mem_erase_of_ne b).mpr v))
    unfold down
    split <;> simp [change,b,w]
  have zdown (z) : z=down i x z ∨ z=change i (down i x z) := by
    unfold down;split
    · exact .inl rfl
    exact .inr (change_twice _ _).symm
  refine ⟨A.flatMap T,⟨?_,?_,?_⟩,?_⟩
  · have u := trace h.1 il c
    simpa only [first,last,if_pos (show P x n=c from rfl),if_neg (Ne.symm par : P y n≠c)] using u
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro z _
      have e : z≠change i z := by
        intro a
        have w := congrFun a i
        simp [change] at w
      unfold T twins first last
      split <;> simp [e,e.symm]
    apply List.Pairwise.imp_of_mem _ h.2.1
    intro r t hr ht ne z hz w hw e
    subst w
    apply ne
    have a := project ((h.2.2 _).mp hr i no) hz
    have b := project ((h.2.2 _).mp ht i no) hw
    exact a.symm.trans b
  · intro z
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨w,hw,e⟩ k hk
      have b : k≠i := fun a => hk (a.symm ▸ hi)
      have d := (h.2.2 _).mp hw k (fun u => hk (List.mem_of_mem_erase u))
      rcases (twin_iff _ _ _ _ _).mp e with rfl|rfl
      · exact d
      simp only [change,if_neg b,d]
    exact fun f => ⟨_,cov z f,(twin_iff _ _ _ _ _).mpr (zdown z)⟩
  intro z f
  have e := twin_edge (cov z f) n i c
  rcases zdown z with a|a
  · rw [←a] at e;exact e
  rw [←change_twice i (down i x z)] at e
  have g := e.symm
  simp only [change_twice] at g
  exact (show Across (change i (down i x z)) (change i (change i (down i x z)))
    (A.flatMap T) by rw [change_twice];exact g) |> fun t =>
      Eq.mp (by rw [←a]) t

theorem contact (nd : I.Nodup) (bound : ∀ r∈I, r<n) (hi : i∈I) (hj : j∈I)
    (ne : j≠i) (x : W) :
    ∃ B, Segment n I x (change j x) B ∧ Edge (change j x) x n ∧
      ∀ z, Face I x z → Across z (change i z) B := by
  have g := flip (bound j hj) x
  have f : Face (I.erase i) x (change j x) := by
    intro k h
    have nk : k≠j := fun e => h (e.symm ▸ (List.mem_erase_of_ne ne).mpr hj)
    simp [change,nk]
  obtain ⟨A,a⟩ := lace (I.erase i) x (change j x) (nd.erase _)
    (fun r h => bound _ (List.mem_of_mem_erase h)) f (RowPair.flip_parity g)
  obtain ⟨B,b,inc⟩ := extend a nd hi (bound i hi) (RowPair.flip_parity g)
  exact ⟨B,b,back g,inc⟩

/-- A closing edge B[final]--x counts as part of the cycle. -/
def onCycle (u v x y : W) (B : List W) :=
  Across u v B ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x)

theorem two_edges (nd : I.Nodup) (bound : ∀ r∈I, r<n) (size : 2≤I.length)
    (hi : i∈I) (hj : j∈I) (f : Face I x z) :
    ∃ y B, Segment n I x y B ∧ Edge y x n ∧
      onCycle z (change i z) x y B ∧ onCycle x (change j x) x y B := by
  by_cases e : j=i
  · subst j
    have ne : I.erase i≠[] := by
      intro h
      have u := List.length_erase_of_mem hi
      rw [h,List.length_nil] at u;omega
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    have ri : r≠i := by intro e;subst r;exact nd.not_mem_erase hr
    obtain ⟨B,b,c,h⟩ := contact nd bound hi (List.mem_of_mem_erase hr) ri x
    exact ⟨_,B,b,c,.inl (h z f),.inl (h x (fun _ _ => rfl))⟩
  obtain ⟨B,b,c,h⟩ := contact nd bound hi hj e x
  exact ⟨_,B,b,c,.inl (h z f),.inr (.inl ⟨rfl,rfl⟩)⟩

end LocalCube
#print axioms LocalCube.two_edges

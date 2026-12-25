import Check
/-! Forward attachment.

`joined_of_forward`: if every element of a list after the first is linked by `T` to some
earlier element, then `T` joins the list. With the position in the repaired P17 path as the
order, this is the connectivity mechanism of the r = 3 construction (every vertex inside a piece
is linked to its path predecessor, every piece start to an earlier piece), and it is the
general Forward Lemma(r). `certifyFwd` is a certificate checker whose connectivity test uses
explicit parent indices: about |L|·(|L|+|T|) steps instead of |L|²·|T| for `Check.grow`. -/
namespace Forward
open DD Flux Check

variable {V : Type}

/-- Abstract forward-attachment lemma. -/
theorem joined_of_forward {T : List (Arc V)} {L : List V}
    (h : ∀ i (hi : i < L.length), 0 < i → ∃ j, ∃ hj : j < i,
      Link T L[i] (L[j]'(Nat.lt_trans hj hi))) : Joined L T := by
  intro p cl
  have key : ∀ i (hi : i < L.length), p L[i] ↔ p (L[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases z : i = 0
      · subst z; exact Iff.rfl
      obtain ⟨j,hj,lk⟩ := h i hi (by omega)
      have e : p L[i] ↔ p L[j] := by
        rcases lk with t|t
        · exact cl _ t
        · exact (cl _ t).symm
      exact e.trans (ih j hj (Nat.lt_trans hj hi))
  intro u hu v hv pu
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
  exact (key j hj).mpr ((key i hi).mp pu)

/-- Executable forward check. `ps` lists a parent index for every position. -/
def fwdOk (T : List (Arc Nat)) (L ps : List Nat) : Bool :=
  (List.range L.length).all fun i =>
    i == 0 || (let j := ps.getD i 0
      decide (j < i) && (T.contains (L.getD i 0, L.getD j 0) || T.contains (L.getD j 0, L.getD i 0)))

theorem fwdSound {T : List (Arc Nat)} {L ps : List Nat} (g : fwdOk T L ps) : Joined L T := by
  apply joined_of_forward
  intro i hi pos
  have w := List.all_eq_true.mp g i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at w
  rcases w with w|⟨lt,w⟩
  · omega
  refine ⟨ps.getD i 0,lt,?_⟩
  have a : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD,hi]
  have b : L.getD (ps.getD i 0) 0 = L[ps.getD i 0]'(Nat.lt_trans lt hi) := by
    have q : ps.getD i 0 < L.length := Nat.lt_trans lt hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q,Option.getD_some]
  rw [a,b] at w
  rcases w with w|w
  · exact .inl w
  · exact .inr w

/-- Certificate theorem with the forward connectivity test. -/
theorem certifyFwd {n r : Nat} {hn : 0<n} {A B L ps : List Nat} {R T : List (Arc Nat)}
    (sz : 3≤(A++B).length) (nd : (A++B).Nodup)
    (v : (A++B).all (valid hn r)) {m : Nat} (c : cover hn r (A++B) m)
    (board : Board R T) (l : (R.map Prod.fst).Perm (A++A))
    (j : (R.map Prod.snd).Perm (B++B)) (order : L.Perm (A++B))
    (g : fwdOk T L ps) (e : T.all (edgeOK hn)) : BandCycle hn r := by
  have s := spans nd v c
  rw [List.map_append] at s
  refine X09_from_switches s (by simpa using sz) (mapped board) ⟨?_,?_⟩ ?_ ?_
  · simpa [List.map_map,Function.comp_def,arc] using l.map (bits n)
  · simpa [List.map_map,Function.comp_def,arc] using j.map (bits n)
  · rw [←List.map_append]
    intro p cl x mx y my
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp mx
    obtain ⟨w,b,rfl⟩ := List.mem_map.mp my
    exact fwdSound g (fun z => p (bits n z))
      (fun t m => cl (arc n t) (List.mem_map_of_mem m)) _ (order.symm.subset a) _ (order.symm.subset b)
  · intro f m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp e t k)
    refine ⟨0,i,?_⟩
    rw [rot_nil]
    exact (oneEdge n).2 (of_decide_eq_true (by simpa using z))

/-- General Forward Lemma for X09 (any n, r): a switch board whose union support satisfies
forward attachment along some listing of the vertices, with every offered edge legal,
gives a Hamilton cycle of the band. -/
theorem X09_from_forward {n r : Nat} {hn : 0<n} {A B L : List (Word n)}
    {R T : List (Arc (Word n))} (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (board : Board R T) (bal : Twice A B R) (order : L.Perm (A++B))
    (fwd : ∀ i (hi : i < L.length), 0 < i → ∃ j, ∃ hj : j < i,
      Link T L[i] (L[j]'(Nat.lt_trans hj hi)))
    (edges : ∀ e ∈ T, OrbAdj hn e.1 e.2) : BandCycle hn r := by
  refine X09_from_switches span sz board bal ?_ edges
  intro p cl x mx y my
  exact joined_of_forward fwd p cl x (order.symm.subset mx) y (order.symm.subset my)
end Forward

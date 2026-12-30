import Insertion
namespace Line.Sample

def factor (b : Nat) (w : W) (i : Nat) := (w.drop i).take b

def leader (N : Nat) (rank : Nat → Nat) (i : Nat) :=
  i ≤ N ∧ ∀ j, j ≤ N → rank i < rank j ∨ (rank i=rank j ∧ i≤j)

theorem leader_exists (N : Nat) (rank : Nat → Nat) : ∃ i, leader N rank i := by
  induction N with
  | zero => exact ⟨0,Nat.le_refl _,fun j e => .inr ⟨by rw [show j=0 by omega],by omega⟩⟩
  | succ N ih =>
    obtain ⟨i,le,m⟩ := ih
    by_cases e : rank (N+1) < rank i
    · refine ⟨N+1,Nat.le_refl _,?_⟩
      intro j h
      by_cases f : j ≤ N
      · have := m j f; omega
      · rw [show j=N+1 by omega];omega
    · refine ⟨i,by omega,?_⟩
      intro j h
      by_cases f : j ≤ N
      · exact m j f
      · rw [show j=N+1 by omega];omega

theorem unique {N i j : Nat} {rank : Nat → Nat} (a : leader N rank i)
    (b : leader N rank j) : i=j := by
  have := a.2 j b.1
  have := b.2 i a.1
  omega

def selected (b N r : Nat) (key : W → Nat) (w : W) :=
  ∃ i, leader N (fun j => key (factor b w j)) i ∧ (i%(r+1)=0 ∨ i=N)

theorem shift (b N : Nat) (w : W) (a j : Nat) (h : j ≤ N) :
    factor b ((w.drop a).take (N+b)) j = factor b w (a+j) := by
  simp only [factor,List.drop_take,List.take_take,List.drop_drop,
    Nat.min_eq_left (show b ≤ N+b-j by omega)]

theorem locate (N r i : Nat) (h : i ≤ N+r) :
    ∃ a j, a ≤ r ∧ j ≤ N ∧ i=a+j ∧ (j%(r+1)=0 ∨ j=N) := by
  by_cases e : N ≤ i
  · exact ⟨i-N,N,by omega,by omega,by omega,.inr rfl⟩
  have l := Nat.mod_lt i (show 0 < r+1 by omega)
  have z := Nat.mod_add_div i (r+1)
  exact ⟨i%(r+1),(r+1)*(i/(r+1)),by omega,by omega,by omega,.inl (Nat.mul_mod_right _ _)⟩

/-- The hitting part of Lemma 10, for any ordering and including repeated factors. -/
theorem hits (q b N r : Nat) (key : W → Nat) (U : List W)
    (complete : ∀ w, words q (N+b) w → selected b N r key w → w ∈ U) :
    Gap.Hits q r (N+b) U := by
  intro w hw
  obtain ⟨e,v⟩ := hw
  obtain ⟨i,l,p⟩ := leader_exists (N+r) (fun j => key (factor b w j))
  obtain ⟨a,j,ha,hj,rfl,f⟩ := locate _ _ _ l
  refine ⟨w.take a, (w.drop a).take (N+b), (w.drop a).drop (N+b),
    complete _ ⟨by simp;omega,(Gap.parts (Gap.parts v).2).1⟩ ?_,?_⟩
  · refine ⟨j,⟨hj,?_⟩,f⟩
    intro k h
    simp only [shift b N w a j hj,shift b N w a k h]
    have := p (a+k) (by omega)
    dsimp only at this
    omega
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]

-- A repeated b-factor at i<j is determined by deleting its second copy.
-- This proof includes the case where the copies overlap.
theorem reconstruct (b i j : Nat) (w v : W) (lt : i<j)
    (e : factor b w i = factor b w j) (f : factor b v i = factor b v j)
    (l : w.take j=v.take j) (r : w.drop (j+b)=v.drop (j+b)) : w=v := by
  have prefixEq (a : Nat) (ha : a ≤ b) : w.take (j+a)=v.take (j+a) := by
    induction a with
    | zero => exact l
    | succ a ih =>
      have h := ih (by omega)
      have ff (x : W) (g : factor b x i = factor b x j) :
          x.take (j+(a+1)) = x.take j ++ ((x.take (j+a)).drop i).take (a+1) := by
        have d := congrArg (List.take (a+1)) g
        simp only [factor,List.take_take,Nat.min_eq_left ha] at d
        rw [List.take_add,List.drop_take,List.take_take,
          Nat.min_eq_left (show a+1 ≤ j+a-i by omega),d]
      rw [ff w e,ff v f,l,h]
  have eq := prefixEq b (by omega)
  calc
    _ = w.take (j+b) ++ w.drop (j+b) := (List.take_append_drop _ _).symm
    _ = v := by rw [eq,r,List.take_append_drop]
end Line.Sample
#print axioms Line.Sample.hits

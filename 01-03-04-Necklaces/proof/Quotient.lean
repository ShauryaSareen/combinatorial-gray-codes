import Eliminate
open DD Flux BandFlow Spectral
namespace Ladder
noncomputable section
open Classical
variable {n r : Nat} {hn : 0<n} {A B : List (Word n)}

def extend (hn : 0<n) (A : List (Word n)) (u : Fn n) (x : Word n) : Int :=
  if w : ∃ a∈A, rep hn x=rep hn a then u w.choose else 0

theorem extension {x : Word n} (na : (A.map (rep hn)).Nodup) (u : Fn n) (mx : x∈A) :
    extend hn A u x=u x := by
  have k : ∃ a∈A, rep hn x=rep hn a := ⟨_,mx,rfl⟩
  rw [extend,dif_pos k]
  have e : ∀ (L : List (Word n)), (L.map (rep hn)).Nodup →
      ∀ a∈L,∀ b∈L, rep hn a=rep hn b → a=b := by
    intro L nd a ma b mb t
    induction L with
    | nil => simp at ma
    | cons c L ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp ma with rfl|ha <;> rcases List.mem_cons.mp mb with rfl|hb
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨b,hb,t.symm⟩))
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨a,ha,t⟩))
      exact ih nd.2 ha hb
  exact congrArg u (e _ na _ k.choose_spec.1 _ mx k.choose_spec.2.symm)

theorem from_extend {u : Fn n} {x : Word n} (ne : extend hn A u x≠0) :
    ∃ a∈A, rep hn x=rep hn a ∧ u a≠0 := by
  unfold extend at ne
  split at ne
  · rename_i h
    exact ⟨_,h.choose_spec.1,h.choose_spec.2,ne⟩
  contradiction

theorem sumLin (hn : 0<n) (A : List (Word n)) (x : Word n) :
    lin (fun u => sumFlip (extend hn A u) x) := by
  intro c d u v
  unfold sumFlip
  rw [←totalMul,←totalMul,←Spectral.sub]
  apply total_eq
  intro i _
  unfold extend
  split <;> simp

theorem sum_rot (hn : 0<n) (A : List (Word n)) (u : Fn n) (x : Word n) (j : Nat) :
    sumFlip (extend hn A u) (rot hn x j)=sumFlip (extend hn A u) x := by
  let s := shift hn j
  let v := shift hn (n-j%n)
  have vs (i : Fin n) : v (s i)=i := shift_cancel _ _ _
  have sv (i : Fin n) : s (v i)=i := by
    apply Fin.ext
    change (j+((n-j%n+i.val)%n))%n=i.val
    rw [Nat.add_mod_mod,←Nat.mod_add_mod j n _,←Nat.add_assoc,Nat.add_sub_of_le
      (Nat.le_of_lt (Nat.mod_lt _ hn)),Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]
  have perm : ((List.finRange n).map s).Perm (List.finRange n) := by
    have nd := Check.nodupBy (indices n) (f:=s) (fun a _ b _ e =>
      (vs a).symm.trans ((congrArg v e).trans (vs b)))
    apply List.perm_iff_count.mpr
    intro i
    have m : i∈(List.finRange n).map s := List.mem_map.mpr ⟨v i,List.mem_finRange _,sv i⟩
    rw [nd.count,(indices n).count,if_pos m,if_pos (List.mem_finRange _)]
  let p := fun i => extend hn A u (changeBit x i)
  have re (L : List (Fin n)) : total p (L.map s)=total (fun i => p (s i)) L := by
    induction L <;>simp_all only [List.map_nil,List.map_cons,Flux.total]
  unfold sumFlip
  rw [←permTotal p perm,re]
  apply total_eq;intro i _
  have eq : changeBit (rot hn x j) i=rot hn (changeBit x (s i)) j := by
    funext k
    change (if k=i then !x (s k) else x (s k))=(if s k=s i then !x (s k) else x (s k))
    by_cases t : k=i
    · simp [t]
    have z : s k≠s i := fun g => t ((vs k).symm.trans ((congrArg v g).trans (vs i)))
    simp [t,z]
  rw [eq]
  simp only [p,extend,rep_rot]

/-- On the quotient, rows are the raw flip sums evaluated on class-constant functions.
No condition on periods or orbit sizes is used. -/
theorem inject (odd : n%2=1) (sp : Spans hn r (A++B))
    (par : ∀ a∈A,∀ b∈A,weight a%2=weight b%2)
    (u : Fn n) (eq : ∀ b∈B, sumFlip (extend hn A u) b=0) :
    ∀ a∈A, u a=0 := by
  obtain ⟨C,h⟩ := cube hn
  have e : extend hn A u=Z := by
    apply nonsingular (r:=r) h odd
    · intro x g
      apply Classical.byContradiction;intro ne
      obtain ⟨a,m,t,_⟩ := from_extend ne
      apply g
      unfold band
      rw [wt_eq t]
      exact sp.2.1 _ (List.mem_append.mpr (.inl m))
    intro x g
    obtain ⟨y,m,t⟩ := List.mem_map.mp (sp.2.2 _ g)
    obtain ⟨j,_,rfl⟩ := rep_rel t
    rw [sum_rot]
    rcases List.mem_append.mp m with l|w
    · unfold sumFlip
      rw [←totalZero (List.finRange n)]
      apply total_eq
      intro i _
      apply Classical.byContradiction;intro ne
      obtain ⟨a,ma,b,_⟩ := from_extend ne
      have z := par _ l _ ma
      rw [←wt_eq b] at z
      have c := changeWeight y i
      cases k : y i
      · have := c.2 k;omega
      have := c.1 k;omega
    exact eq y w
  intro a t
  have nd := sp.1
  rw [List.map_append,List.nodup_append] at nd
  exact (extension nd.1 u t).symm.trans (congrFun e a)
end
end Ladder

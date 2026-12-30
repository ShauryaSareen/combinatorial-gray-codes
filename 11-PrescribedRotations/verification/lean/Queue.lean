import Jobs
namespace DD.Blocks
variable {n : Nat} {hn : 0<n} {l : List (Word n)} {x y : Word n} {J K : Job n}

theorem Job.jump (J : Job n) :
    OriginalNext n J.D.A (flip J.D.A (J.h+1) J.h) := by
  obtain ⟨h,m,D,_,_,rfl⟩ := J;exact D.tert m

theorem Job.nz (J : Job n) : Nonzero (flip J.D.A (J.h+1) J.h) :=
  ⟨0,((altPre (h:=J.h) (x:=J.D.A) true) 0 (by have := J.D.long;omega)).symm.trans J.D.headA⟩

theorem Job.same (e : J.before=K.before) : J.D.A=K.D.A := by
  have p := J.jump
  rw [←untag p.pos p.px]
  change R (stream p.pos J.before) (n-1)=K.D.A
  rw [e];exact untag _ K.jump.px

theorem Job.matching (e : J.before=K.before) : J.after=K.after := by
  have p := J.jump
  rw [Job.same e] at p
  unfold Job.after;rw [Job.same e]
  exact congrArg (tag n) (p.uniqueRight K.jump)

def Unique (q : List (Job n)) := q.Pairwise (fun i j => i.before≠j.before)
def Sorted (q : List (Job n)) := q.Pairwise (fun i j => j.h≤i.h)
def Covers (q : List (Job n)) := ∀ J : Job n, ∃ K∈q, J.before=K.before

theorem collect (l : List (Word n)) :
    ∃ q : List (Job n), Unique q ∧ ∀ J : Job n, J.before∈l → ∃ K∈q, J.before=K.before := by
  induction l with
  | nil => exact ⟨[],List.Pairwise.nil,by simp⟩
  | cons x l ih =>
    obtain ⟨q,N,c⟩ := ih
    by_cases t : ∃ I : Job n, I.before=x
    · obtain ⟨I,rfl⟩ := t
      by_cases v : ∃ K∈q, I.before=K.before
      · refine ⟨q,N,?_⟩
        intro J m
        rcases List.mem_cons.mp m with e|e
        · rw [e];exact v
        exact c J e
      refine ⟨I::q,List.pairwise_cons.mpr ⟨fun K k e => v ⟨K,k,e⟩,N⟩,?_⟩
      intro J m
      rcases List.mem_cons.mp m with e|e
      · exact ⟨I,by simp,e⟩
      obtain ⟨K,k,g⟩ := c J e
      exact ⟨K,List.mem_cons_of_mem _ k,g⟩
    refine ⟨q,N,?_⟩
    intro J m
    rcases List.mem_cons.mp m with e|e
    · exact False.elim (t ⟨J,e⟩)
    exact c J e

theorem queue (ord : Ordered hn l) :
    ∃ q : List (Job n), Unique q ∧ Sorted q ∧ Covers q := by
  obtain ⟨q,N,c⟩ := collect l
  let le := fun i j : Job n => decide (j.h≤i.h)
  have p := List.mergeSort_perm q le
  refine ⟨q.mergeSort le, (p.pairwise_iff (R:=fun i j : Job n => i.before≠j.before)
    (fun e => Ne.symm e)).mpr N,?_,?_⟩
  · have s := List.pairwise_mergeSort (le:=le)
      (fun a b c => by simp [le];omega) (fun a b => by simp [le];omega) q
    simpa [le,Sorted] using s
  intro J
  obtain ⟨a,b,e⟩ := locate ord J.jump J.nz
  obtain ⟨K,k,g⟩ := c J (by rw [e];simp [Job.before])
  exact ⟨K,p.mem_iff.mpr k,g⟩

def Allow (hn : 0<n) (q : List (Job n)) (a b : Word n) :=
  OrbAdj hn a b ∨ ∃ J∈q, (a=J.before ∧ b=J.after) ∨ (a=J.after ∧ b=J.before)

theorem covered {q : List (Job n)} (hn : 0<n) (cov : Covers q) :
    Scheduled hn=Allow hn q := by
  funext a b;apply propext
  constructor
  · rintro (t|⟨J,g⟩)
    · exact Or.inl t
    obtain ⟨K,k,e⟩ := cov J
    rw [e,Job.matching e] at g
    exact Or.inr ⟨K,k,g⟩
  rintro (t|⟨J,_,g⟩)
  · exact Or.inl t
  exact Or.inr ⟨J,g⟩

theorem symmetry (hn : 0<n) (q : List (Job n)) (a b : Word n) :
    Allow hn q a b → Allow hn q b a := by
  rintro (⟨i,j,t,v,g,e⟩|⟨J,k,h⟩)
  · exact Or.inl ⟨j,i,t,v,Ne.symm g,fun u p f => (e u p f).symm⟩
  exact Or.inr ⟨J,k,by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp⟩

end DD.Blocks

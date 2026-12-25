import Parity
import Alphabets

/-! Combine the even obstruction, the explicit two-letter exception and the
constructive odd-length induction. Literal.lean gives a finite digit interface. -/
namespace W1
variable {n b : Nat}

theorem unequal {h : 0<n} {x y : W n} (e : wt x ≠ wt y) : ¬RR h x y := by
  rintro ⟨a,rfl⟩;exact e (rot_wt _ _ _)

theorem two (h : 0<2) : Tour (V 2 1) (RR h) Rise (K 0) (K 1) := by
  let z : W 2 := K 0
  let m : W 2 := fun i => i.val
  let t : W 2 := K 1
  have a : Up z m := ⟨1,rfl,fun j ne => by
    have e : j.val ≠ 1 := fun e => ne (Fin.ext e)
    unfold m z K;omega⟩
  have b : Up m t := ⟨0,rfl,fun j ne => by
    have e : j.val ≠ 0 := fun e => ne (Fin.ext e)
    unfold m t K;omega⟩
  refine ⟨[z,m,t],.cons ⟨.inl a,fun _ => a⟩ (.cons ⟨.inl b,fun _ => b⟩ (.one _)),?_,?_,?_⟩
  · intro x l i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    exact ⟨by rcases l with rfl|rfl|rfl <;> simp [z,m,t,K] <;> omega,fun _ => trivial⟩
  · have := wtUp a
    have := wtUp b
    rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,by simp⟩
    · intro y v;simp at v;rcases v with rfl|rfl <;> exact unequal (by omega)
    intro y v;rw [List.mem_singleton.mp v];exact unequal (by omega)
  intro w v
  have aux : ∀ u : W 2, w 0=u 0 → w 1=u 1 → w=u := by
    intro u e f;funext i
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> assumption
  have c := (v 0).1
  have d := (v 1).1
  by_cases f : w 0=0
  · by_cases g : w 1=0
    · exact ⟨z,by simp,0,aux _ f g⟩
    exact ⟨m,by simp,0,aux _ f (show w 1=1 by omega)⟩
  by_cases g : w 1=0
  · exact ⟨m,by simp,1,aux _ (show w 0=1 by omega) g⟩
  exact ⟨t,by simp,0,aux _ (show w 0=1 by omega) (show w 1=1 by omega)⟩

theorem constructive (h : 0<n) (v : 2≤b) (caseOK : n%2=1 ∨ (n=2 ∧ b=2)) :
    Tour (V n (b-1)) (RR h) Rise (K 0) (K (b-1)) := by
  rcases caseOK with o|⟨rfl,rfl⟩
  · have eq : RR h=(full h o).R := by
      funext x y;apply propext
      exact ⟨fun ⟨a,e⟩ => ⟨a,congrFun e⟩,fun ⟨a,e⟩ => ⟨a,funext e⟩⟩
    rw [eq];exact allOdd h o b v
  exact two h

/-- Existence has no prescribed endpoints or orientation in its definition. -/
def Listing (h : 0<n) (b : Nat) := ∃ s t, Tour (Valid (U n) (b-1)) (RR h) Step s t

/-- Classification for every positive length and every finite ordered alphabet of size at least two. -/
theorem classification (h : 0<n) (v : 2≤b) :
    Listing h b ↔ n%2=1 ∨ (n=2 ∧ b=2) := by
  constructor
  · rintro ⟨s,t,r⟩
    apply Classical.byContradiction; intro e
    exact obstruction (q:=b-1) h (by omega) (by omega) (by omega) s t r
  exact fun c => ⟨_,_,(constructive h v c).weak (fun _ _ r => r.1)⟩
end W1

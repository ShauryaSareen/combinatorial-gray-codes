import Odd
import Lift
namespace DD
variable {n : Nat} {hn : 0<n} {l : List (Word n)}
private theorem realEdge {x y : W} {d : Nat} (h : dist x y d=1) : Edge x y d := by
  have zero : ∀ k, dist x y k=0 → ∀ i, i<k → x i=y i := by
    intro k
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro g i le
      rw [dist] at g
      split at g
      · by_cases u : i=k
        · subst i; assumption
        exact ih (by omega) i (by omega)
      omega
  induction d with
  | zero => simp [dist] at h
  | succ d ih =>
    rw [dist] at h
    split at h
    · obtain ⟨j,b,p,r⟩ := ih (by omega)
      refine ⟨j,by omega,p,?_⟩
      intro i g t
      by_cases u : i=d
      · subst i; assumption
      exact r i (by omega) t
    exact ⟨d,by omega,by assumption,fun i a g => zero d (by omega) i (by omega)⟩

private theorem hs (a b : Word n) (g : hamming hn a b=1) : hamming hn b a=1 := by
  obtain ⟨i,f,k,h⟩ := realEdge g
  exact Edge.one ⟨i,f,Ne.symm k,fun j u v => (h j u v).symm⟩

def dotWord (n : Nat) (b : Bool) : Word n := fun i => if i.val=0 then !b else b
private theorem neighbor {x : Word n} {b : Bool} (g : hamming hn x (fun _ => b)=1) :
    ∃ j, j<n ∧ rot hn (dotWord n b) j=x := by
  obtain ⟨i,u,f,h⟩ := realEdge g
  have t : rot hn x i=dotWord n b := by
    funext k
    simp only [rot,dotWord]
    by_cases g : k.val=0
    · simp [g,Nat.mod_eq_of_lt u]
      simp only [stream,Nat.mod_eq_of_lt u] at f
      cases b <;> simp_all
    have ne : (i+k.val)%n≠i := by
      by_cases w : i+k.val<n
      · rw [Nat.mod_eq_of_lt w];omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    rw [if_neg g]
    have e := Nat.mod_lt (i+k.val) hn
    simpa [stream,Nat.mod_eq_of_lt e] using h _ e ne
  refine ⟨(n-i)%n,Nat.mod_lt _ hn,?_⟩
  rw [rot_red,←t,rot_add,show i+(n-i)=n by omega,←rot_red,Nat.mod_self,rot_nil]

private theorem endAt (h : Code hn l) (b : Bool) :
    (∃ u, l=(fun _ => b)::u) ∨ (∃ u, l=u++[(fun _ => b)]) := by
  obtain ⟨x,m,⟨i,_,rfl⟩,_⟩ := h.2.1 (fun _ => b)
  change (fun _ => b) ∈ l at m
  obtain ⟨a,d,e⟩ := List.append_of_mem m
  cases d with
  | nil => exact .inr ⟨a,e⟩
  | cons y d =>
    cases k : a.reverse with
    | nil =>
      have f := congrArg List.reverse k
      simp at f
      exact .inl ⟨_,by simpa [f] using e⟩
    | cons z t =>
      have f := congrArg List.reverse k
      simp at f
      rw [f,List.append_assoc] at e
      have u := h.2.2 z (fun _ => b) t.reverse (y::d) e
      have v := h.2.2 (fun _ => b) y (t.reverse++[z]) d (by simpa using e)
      have nd := h.1
      rw [e] at nd
      obtain ⟨w,_,_,s⟩ := h.2.1 (dotWord n b)
      obtain ⟨j,y1,y2⟩ := neighbor u
      obtain ⟨k,z1,z2⟩ := neighbor (hs _ _ v)
      have r : z=w := s z (by rw [e];simp) j y1 y2
      have p : y=w := s y (by rw [e];simp) k z1 z2
      have a := (List.nodup_append.mp nd).2.1
      have g := (List.nodup_cons.mp a).1
      exact (g (by simp [r,p])).elim

private theorem backwards (h : Code hn l) : Code hn l.reverse := by
  refine ⟨(List.reverse_perm _).nodup_iff.mpr h.1,by simpa using h.2.1,?_⟩
  intro x y u v g
  have e := congrArg List.reverse g
  apply hs
  exact h.2.2 y x v.reverse u.reverse (by simpa using e)

theorem prescribedEnds (hn : 0<n) (odd : n%2=1) :
    ∃ w, Code hn ((fun _ => false)::w++[(fun _ => true)]) := by
  obtain ⟨l,h⟩ := P17_odd hn odd
  have aux : ∃ w, Code hn ((fun _ => false)::w) := by
    rcases endAt h false with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact ⟨w,h⟩
    exact ⟨w.reverse,by simpa using backwards h⟩
  obtain ⟨w,f⟩ := aux
  have ne : (fun _ : Fin n => false) ≠ (fun _ => true) := by
    intro e;have := congrFun e ⟨0,hn⟩;contradiction
  rcases endAt f true with ⟨q,m⟩|⟨q,m⟩
  · exact (ne (List.cons.inj m).1).elim
  cases q with
  | nil => exact (ne (List.cons.inj m).1).elim
  | cons a q =>
    obtain ⟨_,t⟩ := List.cons.inj m
    exact ⟨q,by simpa [t] using f⟩
end DD

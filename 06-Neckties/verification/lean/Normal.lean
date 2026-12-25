import Coordinates
namespace Literal
open Eight Eight.Halves
def front (n : Nat) : Cut (Fin (n+1)) (Fin 1) (Fin n) where
  l _ := 0
  r := Fin.succ
  li := by simp [Fin.ext_iff] <;> intros <;> omega
  ri := by simp [Fin.ext_iff] <;> intros <;> omega
  sep := by simp [Fin.ext_iff] <;> intros <;> omega
  all i := by
    by_cases h : i.val=0
    · exact .inl ⟨0,by apply Fin.ext; simp <;> omega⟩
    exact .inr ⟨⟨i.val-1,by omega⟩,by apply Fin.ext; simp <;> omega⟩

def last (n : Nat) : Cut (Fin (n+1)) (Fin 1) (Fin n) where
  l _ := ⟨n,by omega⟩
  r i := ⟨i.val,by omega⟩
  li := by simp [Fin.ext_iff] <;> intros <;> omega
  ri := by simp [Fin.ext_iff] <;> intros <;> omega
  sep := by simp [Fin.ext_iff] <;> intros <;> omega
  all i := by
    by_cases h : i.val=n
    · exact .inl ⟨0,by apply Fin.ext; simp <;> omega⟩
    exact .inr ⟨⟨i.val,by omega⟩,by apply Fin.ext; simp <;> omega⟩

def halves (m : Nat) : Cut (Fin (2*m)) (Fin m) (Fin m) where
  l i := ⟨i.val,by omega⟩
  r i := ⟨2*m-1-i.val,by omega⟩
  li := by simp [Fin.ext_iff] <;> intros <;> omega
  ri := by simp [Fin.ext_iff] <;> intros <;> omega
  sep := by simp [Fin.ext_iff] <;> intros <;> omega
  all i := by
    by_cases h : i.val<m
    · exact .inl ⟨⟨i.val,h⟩,rfl⟩
    exact .inr ⟨⟨2*m-1-i.val,by omega⟩,by apply Fin.ext; simp <;> omega⟩

variable {n m : Nat} {U : Type} {T : U → U → Prop} {N : U → U}
def addBit (b : Block (Fin n) U T N) :
    Block (Fin (n+1)) (Bool × U) (BitStep T) (more N) :=
  Block.pair (front n) Block.bit b

def wrap {q : Cube} (b : Block (Fin n) q.W q.step q.neg) :
    Block (Fin (n+2)) (grow q).W (grow q).step (grow q).neg :=
  addBit (Block.pair (last n) Block.bit b)

theorem wrapRev {q : Cube} (b : Block (Fin n) q.W q.step q.neg)
    (h : ∀ x, b.read (x ∘ Fin.rev)=q.rev (b.read x)) (x) :
    (wrap b).read (x ∘ Fin.rev)=(grow q).rev ((wrap b).read x) := by
  let f : Fin n → Fin (n+2) := fun i => ⟨i.val+1,by omega⟩
  refine Prod.ext (congrArg x (Fin.ext ?_)) (Prod.ext (congrArg x (Fin.ext ?_)) ?_)
  · simp [front,last,Fin.rev]
  · simp [front,last,Fin.rev]
  change b.read (fun i => x (f i).rev)=q.rev (b.read (x ∘ f))
  rw [← h]
  apply congrArg b.read
  funext i
  exact congrArg x (Fin.ext (by simp [f,Fin.rev]; omega))

structure Mirror (n : Nat) (q : Cube) where
  b : Block (Fin n) q.W q.step q.neg
  rev : ∀ x, b.read (x ∘ Fin.rev) = q.rev (b.read x)
def oddBlock : (m : Nat) → Mirror (2*m+1) (cube m)
| 0 => ⟨Block.bit,fun _ => rfl⟩
| m+1 => by
  rw [Nat.mul_succ]
  exact ⟨wrap (oddBlock m).b,wrapRev _ (oddBlock m).rev⟩

def bothHalves (b : Block (Fin m) U T N) : Iso (model (@Fin.rev (2*m))) (pairModel T N) := by
  let p := halves m
  let a := Block.pair p b b
  have h : ∀ x, a.read (x ∘ Fin.rev)=(a.read x).swap := by
    intro x
    refine Prod.ext (congrArg b.read ?_) (congrArg b.read ?_)
    · funext i;exact congrArg x (Fin.ext (by simp [p,halves,Fin.rev];omega))
    · funext i;exact congrArg x (Fin.ext (by simp [p,halves,Fin.rev];omega))
  refine ⟨a.read,a.inj,a.sur,?_,?_⟩
  · intro x y
    change one x y ↔ Halves.edge T (a.read x) (a.read y)
    rw [a.adj]
    exact (or_congr and_comm Iff.rfl).trans or_comm
  intro x y
  change orbit Fin.rev x y ↔ Halves.equiv N (a.read x) (a.read y)
  have c (x) : a.read (inv x)=Halves.neg N (a.read x) := a.flip x
  simp only [orbit,Halves.equiv,← c,← h,a.eq]
  have u : inv x ∘ Fin.rev = inv (x ∘ Fin.rev) := rfl
  rw [u]

def single (q : Cube) (b : Block (Fin n) q.W q.step q.neg)
    (r : Fin n → Fin n) (h : ∀ x, b.read (x ∘ r)=q.rev (b.read x)) :
    Iso (model r) ⟨q.W,q.step,RC q⟩ := by
  refine ⟨b.read,b.inj,b.sur,b.adj,?_⟩
  intro x y
  change orbit r x y ↔ RC q (b.read x) (b.read y)
  simp only [orbit,RC,Eight.R,← h,← b.flip,b.eq,or_assoc]

theorem evenIso (m : Nat) (pos : 0<m) :
    Nonempty (Iso (model (@Fin.rev (2*m))) (paired m)) := by
  match m with
  | 0 => omega
  | 1 => exact ⟨bothHalves Block.bit⟩
  | j+2 =>
    simp only [paired]
    split
    · have e : j+2=2*(j/2)+1+1 := by omega
      rw [e]
      exact ⟨bothHalves (addBit (oddBlock (j/2)).b)⟩
    have e : j+2=2*(j/2)+1+1+1 := by omega
    rw [e]
    exact ⟨bothHalves (addBit (addBit (oddBlock (j/2)).b))⟩

abbrev strings (n : Nat) := model (@Fin.rev n)
theorem transport (n : Nat) (pos : 0<n) :
    Nonempty (Iso (strings n) (problem (n/2) (n%2))) := by
  generalize a : n/2 = m
  generalize b : n%2 = f
  rcases (show f=0 ∨ f=1 by omega) with rfl|rfl
  · rw [show n=2*m by omega]
    exact evenIso m (by omega)
  rw [show n=2*m+1 by omega]
  exact ⟨single _ (oddBlock m).b Fin.rev (oddBlock m).rev⟩

theorem neckties (n : Nat) (pos : 0<n) :
    (∃ s : List (Fin n → Bool), s.Nodup ∧ DD.Walk one s ∧
      Transversal (· ∈ s) (orbit Fin.rev)) ↔ n%4≠0 := by
  obtain ⟨e⟩ := transport n pos
  exact e.paths.trans (Eight.neckties n pos)
end Literal

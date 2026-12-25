import Cycles
namespace Literal
open Eight
variable {I : Type} {n : Nat} {r : I → I}
theorem splitPairs [DecidableEq I] (h : ∀ i, r (r i)=i) (s : List I)
    (d : s.Nodup) (u : ∀ i∈s, r i∈s) :
    ∃ p q : List I, (q ++ (p ++ (p.map r).reverse)).Perm s ∧
      (∀ i∈q, r i=i) ∧ (∀ i∈p, r i≠i) := by
  match s with
  | [] => exact ⟨[],[],by simp⟩
  | x::t =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    by_cases e : r x=x
    · have c : ∀ i ∈ t, r i ∈ t := by
        intro i m
        rcases List.mem_cons.mp (u i (List.mem_cons_of_mem _ m)) with j|j
        · have w : i=x := by rw [← h i,j,e]
          exact False.elim (a (w ▸ m))
        exact j
      obtain ⟨p,q,z,f,g⟩ := splitPairs h t b c
      exact ⟨p,x::q,z.cons x,by simp [e]; exact f,g⟩
    have l := (List.mem_cons.mp (u x (by simp))).resolve_left e
    have c : ∀ i ∈ t.erase (r x), r i ∈ t.erase (r x) := by
      intro i m
      obtain ⟨ne,k⟩ := b.mem_erase_iff.mp m
      apply b.mem_erase_iff.mpr
      constructor
      · intro j
        have w : i=x := by rw [← h i,j,h]
        exact a (w ▸ k)
      exact (List.mem_cons.mp (u i (List.mem_cons_of_mem _ k))).resolve_left
        (fun j => ne (by rw [← h i,j]))
    obtain ⟨p,q,z,f,g⟩ := splitPairs h _ (b.erase _) c
    refine ⟨x::p,q,?_,f,?_⟩
    · simp only [List.map_cons,List.reverse_cons]
      apply List.perm_middle.trans
      apply List.Perm.cons
      change (q ++ (p ++ ((p.map r).reverse ++ [r x]))).Perm t
      rw [← List.append_assoc p, ← List.append_assoc q]
      exact List.perm_append_comm.trans ((z.cons _).trans (List.perm_cons_erase l).symm)
    intro i k
    rcases List.mem_cons.mp k with rfl|t
    · exact e
    exact g i t
termination_by s.length
decreasing_by
  all_goals simp
  all_goals have := List.length_erase_le (a:=r x) (l:=t); omega

def name (s : List I) (len : s.length=n) (i : Fin n) : I := s[i.val]'(by omega)

structure Label (I : Type) (n : Nat) where
  atPos : Fin n → I
  inj : ∀ i j, atPos i=atPos j → i=j
  sur : ∀ y, ∃ i, atPos i=y

def naming (s : List I) (len : s.length=n) (d : s.Nodup) (c : ∀ i, i∈s) :
    Label I n where
  atPos := name s len
  inj := by
    intro i j e
    refine Fin.ext (Eight.Halves.ix (i:=i.val) (j:=j.val) (u:=name s len i) d ?_ ?_)
    · exact List.getElem?_eq_getElem (by omega)
    · rw [e]; exact List.getElem?_eq_getElem (by omega)
  sur := by
    intro y
    obtain ⟨i,j,a⟩ := List.getElem_of_mem (c y)
    exact ⟨⟨i,by omega⟩,a⟩

def relabel (p : Label I n) :
    Block I (Bits (Fin n)) one inv where
  read x := x ∘ p.atPos
  inj := by
    intro x y h
    funext i
    obtain ⟨j,rfl⟩ := p.sur i
    exact congrFun h j
  sur := by
    classical
    intro x
    let f i := Classical.choose (p.sur i)
    have e (i) : p.atPos (f i)=i := Classical.choose_spec (p.sur i)
    exact ⟨x ∘ f,funext fun i => congrArg x (p.inj _ _ (e _))⟩
  adj := by
    intro x y
    constructor
    · rintro ⟨i,t,u⟩
      obtain ⟨j,rfl⟩ := p.sur i
      exact ⟨j,t,fun k v => u _ (fun e => v (p.inj _ _ e))⟩
    rintro ⟨j,t,u⟩
    refine ⟨p.atPos j,t,?_⟩
    intro i v
    obtain ⟨k,rfl⟩ := p.sur i
    exact u _ (fun e => v (congrArg p.atPos e))
  flip _ := rfl

theorem reflect (p : List I) (len : p.length=n) (e : p.map r=p.reverse) (x : Bits I) :
    (x ∘ r) ∘ name p len = (x ∘ name p len) ∘ Fin.rev := by
  funext i
  have a : (p.map r)[i.val]?=p.reverse[i.val]? := by rw [e]
  rw [List.getElem?_map,List.getElem?_reverse (by omega),List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at a
  change x (r (name p len i))=x (name p len i.rev)
  apply congrArg x
  unfold name
  rw [Option.some.inj a]
  congr 1
  simp [Fin.rev]; omega

theorem withTail (m : Nat) (p : List I) (len : p.length=2*m+1) (e : p.map r=p.reverse)
    (q : List I) (f : ∀ i∈q, r i=i) :
    ∃ b : Block (Fin (2*m+1+q.length)) (extra m q.length).W
      (extra m q.length).step (extra m q.length).neg,
      ∀ (u : (q++p).length=2*m+1+q.length) (x : Bits I),
        b.read ((x ∘ r) ∘ name (q++p) u)=
        (extra m q.length).rev (b.read (x ∘ name (q++p) u)) := by
  induction q with
  | nil =>
    refine ⟨(oddBlock m).b,?_⟩
    intro u x
    change (oddBlock m).b.read ((x ∘ r) ∘ name p len)=
      (cube m).rev ((oddBlock m).b.read (x ∘ name p len))
    rw [reflect p len e,(oddBlock m).rev]
  | cons y q ih =>
    obtain ⟨b,h⟩ := ih (fun i t => f i (by simp [t]))
    refine ⟨addBit b,?_⟩
    intro u x
    have j : (q++p).length=2*m+1+q.length := by simp;omega
    have z : x (r y)=x y := congrArg x (f _ (by simp))
    exact Prod.ext z (h j x)

def compose {U : Type} {T : U → U → Prop} {N : U → U}
    (a : Block (Fin n) U T N) (p : Label I n) : Block I U T N where
  read x := a.read ((relabel p).read x)
  inj x y h := (relabel p).inj _ _ (a.inj _ _ h)
  sur u := by
    obtain ⟨b,rfl⟩ := a.sur u
    obtain ⟨z,rfl⟩ := (relabel p).sur b
    exact ⟨z,rfl⟩
  adj x y := ((relabel p).adj x y).trans (a.adj _ _)
  flip x := by rw [(relabel p).flip,a.flip]
end Literal

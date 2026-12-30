import RealLimit
import Theorem8
namespace Transfer

def bit (a : Nat) := a != 0
def sym (b : Bool) : Nat := if b then 1 else 0
abbrev encode (w : Edits.W) : Line.W := w.map sym
abbrev decode (w : Line.W) : Edits.W := w.map bit

@[simp] theorem bitSym (w : Edits.W) : decode (encode w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact congrArg (List.cons _) ih

theorem symBit (w : Line.W) (h : Line.valid 2 w) : encode (decode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨e,v⟩ := (Line.valid_cons _ _ _).mp h
    have : a=0 ∨ a=1 := by omega
    rcases this with rfl|rfl <;> exact congrArg (List.cons _) (ih v)

@[simp] theorem good (w : Edits.W) : Line.valid 2 (encode w) := by
  intro a h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> decide

@[simp] theorem zeros (n : Nat) : encode (Edits.Z n) = Line.Z n := by
  simp [encode,Line.Z,Edits.Z,sym]
@[simp] theorem zeros' (n : Nat) : decode (Line.Z n) = Edits.Z n := by
  simp [decode,Line.Z,Edits.Z,bit]

theorem wt (x : Edits.W) : Line.wt (encode x)=x.count true := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [encode,Line.wt,sym] at * <;> exact ih

theorem forwardRead {x w} (h : Edits.Reads x w) : Line.Reads (encode x) (encode w) := by
  rcases h with ⟨i,r,s,e⟩|⟨a,s,e⟩
  · exact .inl ⟨i,r,encode s,by simpa [encode,Edits.Z,Line.Z,sym,List.map_drop] using congrArg encode e⟩
  · exact .inr ⟨a,encode s,by simpa [encode,Edits.Z,Line.Z,sym] using congrArg encode e⟩

theorem backRead {x w} (h : Line.Reads x w) : Edits.Reads (decode x) (decode w) := by
  rcases h with ⟨i,r,s,e⟩|⟨a,s,e⟩
  · exact .inl ⟨i,r,decode s,by simpa [decode,Edits.Z,Line.Z,bit,List.map_drop] using congrArg decode e⟩
  · exact .inr ⟨a,decode s,by simpa [decode,Edits.Z,Line.Z,bit] using congrArg decode e⟩

theorem forwardEdge {x y} (f : Edits.Flip x y) : Line.Adj (encode x) (encode y) := by
  obtain ⟨p,s,b,rfl,rfl⟩ := f
  exact ⟨encode p,encode s,sym b,sym (!b),by cases b <;> decide,
    by simp [encode],by simp [encode]⟩

theorem backEdge {x y} (f : Line.Adj x y) (a : Line.valid 2 x) (b : Line.valid 2 y) :
    Edits.Flip (decode x) (decode y) := by
  obtain ⟨p,s,c,d,h,rfl,rfl⟩ := f
  simp at a b
  have e : bit d = !bit c := by
    have : (c=0 ∧ d=1) ∨ (c=1 ∧ d=0) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  exact ⟨decode p,decode s,bit c,by simp [decode],by simp [decode,e]⟩

theorem forward {B m x y v} (t : Edits.Trace B x y m v) :
    ∃ p, Line.Walk (encode x) (encode y) (m+1) p ∧
      (∀ z, p z → Line.Legal 2 B z) ∧ (∀ z, v z → p (encode z)) := by
  induction t with
  | nil h =>
    exact ⟨_,.one _,by rintro z rfl;exact ⟨good _,by rw [wt]; exact h⟩,
      by rintro z rfl;rfl⟩
  | @snoc y z n v _ e h ih =>
    obtain ⟨p,w,a,b⟩ := ih
    refine ⟨_,w.glue (forwardEdge e) (Line.Walk.one _),?_,?_⟩
    · rintro x (l|rfl)
      · exact a _ l
      · exact ⟨good _,by rw [wt];exact h⟩
    · rintro u (l|rfl)
      · exact .inl (b _ l)
      · exact .inr rfl

theorem back {B m x y p} (t : Line.Walk x y m p) (ok : ∀ z, p z → Line.Legal 2 B z) :
    ∃ n v, Edits.Trace B (decode x) (decode y) n v ∧ m=n+1 ∧ ∀ z, p z → v (decode z) := by
  induction t with
  | one x =>
    have h := ok x rfl
    have l : Edits.Legal B (decode x) := by
      unfold Edits.Legal
      rw [←wt,symBit x h.1]
      exact h.2
    exact ⟨_,_,.nil l,rfl,by rintro z rfl;rfl⟩
  | @glue x y z t m n p r a e b u v =>
    obtain ⟨i,g,c,d,f⟩ := u (fun _ h => ok _ (.inl h))
    obtain ⟨j,k,l,h,yz⟩ := v (fun _ h => ok _ (.inr h))
    have edge := backEdge e (ok _ (.inl a.info.2.2.1)).1 (ok _ (.inr b.info.2.1)).1
    obtain ⟨V,T,F⟩ := (c.snoc edge l.ends.2.2.1).join l
    refine ⟨_,_,T,by omega,?_⟩
    rintro w (o|o)
    · exact F _ (.inl (.inl (f _ o)))
    · exact F _ (.inr (yz _ o))

theorem equivalent (k B m : Nat) :
    Edits.Covers k B m ↔ Line.Covers 2 k (k+1) B m := by
  constructor
  · rintro ⟨y,v,t,h⟩
    obtain ⟨p,a,b,c⟩ := forward t
    rw [zeros] at a
    refine ⟨_,_,a,b,?_⟩
    intro w l e
    obtain ⟨x,r,s⟩ := h (decode w) (by simp [decode,l])
    have u := forwardRead s
    rw [symBit _ e] at u
    exact ⟨_,c _ r,u⟩
  · rintro ⟨y,p,t,ok,h⟩
    obtain ⟨n,v,a,e,b⟩ := back (B:=B) t ok
    rw [zeros',show n=m by omega] at a
    refine ⟨_,_,a,?_⟩
    intro w l
    obtain ⟨x,r,s⟩ := h (encode w) (by simp [encode,l]) (good _)
    exact ⟨_,b _ r,by simpa only [bitSym] using backRead s⟩
end Transfer
#print axioms Transfer.equivalent

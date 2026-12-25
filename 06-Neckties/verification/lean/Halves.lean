import Suffix
import OddTies
namespace Eight.Halves
open Ring Lift DD
variable {W : Type} {D : Nat} {N : W → W} {T : W → W → Prop}
def edge (T : W → W → Prop) (x y : W × W) :=
  (x.1=y.1 ∧ T x.2 y.2) ∨ (x.2=y.2 ∧ T x.1 y.1)
def neg (N : W → W) (x : W × W) := (N x.1,N x.2)
def equiv (N : W → W) (x y : W × W) :=
  x=y ∨ x.swap=y ∨ neg N x=y ∨ (neg N x).swap=y
structure Chart (D : Nat) (N : W → W) (T : W → W → Prop) where
  h : Bool → Nat → W
  onto : ∀ x, ∃ b i, i<2*D ∧ h b i=x
  inj : ∀ a b i j, i<2*D → j<2*D → h a i=h b j → a=b ∧ i=j
  flip : ∀ b i, N (h b i)=h (!b) i
  iso : ∀ x y, T x y → T (N x) (N y)
  step : ∀ b i j, i<2*D → j<2*D → near D i j → T (h b i) (h b j)
  cross : ∀ b i j, i<2*D → j<2*D → i+D=j ∨ j+D=i → T (h b i) (h (!b) j)
namespace Chart
variable (c : Chart D N T)
def tile (p : Pair) (e : Bool) := (c.h e p.i,c.h (xor e p.sign) p.j)
def has (p : Pair) (x : W × W) :=
  ∃ e, x=c.tile p e ∨ x=(c.tile p e).swap
def fibre (a : V) (x : W × W) := ok D a ∧ c.has (key D a) x

theorem change (p : Pair) (e : Bool) :
    c.tile p.swap (xor e p.sign)=(c.tile p e).swap := by
  cases p with | mk b _ _ => cases b <;> cases e <;> rfl

theorem reverse {p : Pair} {x : W × W} (f : c.has p x) : c.has p x.swap := by
  rcases f with ⟨e,rfl|rfl⟩
  · exact ⟨e,.inr rfl⟩
  exact ⟨e,.inl rfl⟩

theorem switch {p : Pair} {x : W × W} (f : c.has p x) : c.has p.swap x := by
  rcases f with ⟨e,rfl|rfl⟩
  · exact ⟨_,.inr (congrArg Prod.swap (c.change p e)).symm⟩
  exact ⟨_,.inl (c.change p e).symm⟩

theorem complement (p : Pair) (e : Bool) : neg N (c.tile p e)=c.tile p (!e) := by
  simp only [neg,tile,c.flip]
  cases p with | mk b _ _ => cases b <;> cases e <;> rfl

theorem both {p : Pair} {x : W × W} (f : c.has p x) : c.has p (neg N x) := by
  rcases f with ⟨e,rfl|rfl⟩
  · exact ⟨_,.inl (c.complement p e)⟩
  exact ⟨_,.inr (congrArg Prod.swap (c.complement p e))⟩

theorem revEdge {x y : W × W} (f : edge T x y) : edge T x.swap y.swap :=
  Or.symm f

theorem equivHas {a : V} {x y : W × W} (h : c.fibre a x) (e : equiv N x y) :
    c.fibre a y := by
  refine ⟨h.1,?_⟩
  rcases e with rfl|rfl|rfl|rfl
  · exact h.2
  · exact c.reverse h.2
  · exact c.both h.2
  exact c.reverse (c.both h.2)

theorem same {p : Pair} {x y : W × W} (f : c.has p x) (g : c.has p y) : equiv N x y := by
  rcases f with ⟨e,rfl|rfl⟩ <;> rcases g with ⟨d,rfl|rfl⟩ <;> cases e <;> cases d <;>
    simp only [equiv,Prod.swap_swap, show ∀ t, neg N (Prod.swap t)=(neg N t).swap from fun _ => rfl,
     c.complement,Bool.not_false,Bool.not_true] <;> simp

theorem unique {p q : Pair} (f : Pair.valid D p) (g : Pair.valid D q)
    {e d : Bool} (a : c.tile p e=c.tile q d) : p=q := by
  have h := c.inj e d _ _ f.1 g.1 (congrArg Prod.fst a)
  have k := c.inj (xor e p.sign) (xor d q.sign) _ _ f.2 g.2 (congrArg Prod.snd a)
  cases p;cases q
  cases e <;> cases d <;> simp_all

theorem compare {p q : Pair} (f : Pair.valid D p) (g : Pair.valid D q)
    {x : W × W} (a : c.has p x) (b : c.has q x) : p.same q := by
  have w : Pair.valid D q.swap := ⟨g.2,g.1⟩
  rcases a with ⟨e,rfl|rfl⟩ <;> rcases b with ⟨d,k|k⟩
  · exact .inl (c.unique f g k)
  · exact .inr (c.unique f w (k.trans (c.change q d).symm))
  · exact .inr (c.unique f w ((congrArg Prod.swap k).trans (c.change q d).symm))
  exact .inl (c.unique f g (congrArg Prod.swap k))

theorem coversAll (x : W × W) : ∃ i, c.fibre i x := by
  obtain ⟨e,i,hi,ei⟩ := c.onto x.1
  obtain ⟨d,j,hj,dj⟩ := c.onto x.2
  let p : Pair := ⟨xor e d,i,j⟩
  have r : c.has p x := by
    refine ⟨e,.inl (Prod.ext ei.symm ?_)⟩
    have : xor e p.sign=d := by unfold p;cases e <;> cases d <;> rfl
    simp only [tile,this];exact dj.symm
  obtain ⟨v,k,z⟩ := covers p (D:=D) ⟨hi,hj⟩
  refine ⟨v,k,?_⟩
  rcases z with z|z
  · rw [z];exact r
  rw [z];exact c.switch r

theorem advance {p q : Pair} (f : Pair.valid D p) (g : Pair.valid D q)
    (b : basic D p q) (e : Bool) : edge T (c.tile p e) (c.tile q e) := by
  rcases b with ⟨h,⟨u,v⟩|⟨u,v⟩⟩|⟨h,u,v⟩
  · exact .inl ⟨congrArg (c.h e) u,by simp only [tile,h];exact c.step _ _ _ f.2 g.2 v⟩
  · exact .inr ⟨by simp only [tile,h,u],c.step _ _ _ f.1 g.1 v⟩
  have t : xor e q.sign= !xor e p.sign := by
    generalize p.sign=a at *;generalize q.sign=b at *;cases a <;> cases b <;> cases e <;> simp_all
  exact .inl ⟨congrArg (c.h e) u,by simp only [tile,t];exact c.cross _ _ _ f.2 g.2 v⟩

theorem move : Step (fun a b => travel D a b ∧ ok D b) (edge T) c.fibre := by
  intro a b h x f
  have j := f.1
  have k : ok D b := by
    exact h.2
  have w : ∀ e, ∃ y, edge T (c.tile (key D a) e) y ∧ c.fibre b y := by
    intro e
    have g := Ring.valid k
    rcases h.1 with z|z
    · exact ⟨_,c.advance (Ring.valid j) g z e,k,e,.inl rfl⟩
    exact ⟨_,c.advance (Ring.valid j) (q:=(key D b).swap) ⟨g.2,g.1⟩ z e,k,
      c.switch (p:=(key D b).swap) ⟨e,.inl rfl⟩⟩
  rcases f.2 with ⟨e,rfl|rfl⟩
  · exact w e
  obtain ⟨y,l,q⟩ := w e
  exact ⟨_,revEdge l,q.1,c.reverse q.2⟩
theorem guard {l : List V} {a b : V} (h : Route (travel D) a l b)
    (valid : ∀ i∈l, ok D i) : Route (fun a b => travel D a b ∧ ok D b) a l b := by
  induction h with
  | one => exact .one _
  | join _ e r f g =>
    obtain ⟨w,k⟩ := r.cons
    exact (f (fun _ i => valid _ (List.mem_append_left _ i))).join
      ⟨e,valid _ (List.mem_append_right _ (by rw [k];simp))⟩
      (g (fun _ i => valid _ (List.mem_append_right _ i)))

def inv (N : W → W) (x : W × W) := (neg N x).swap

theorem invert : Carries (edge T) c.fibre (inv N) := by
  constructor
  · intro i x m;exact ⟨m.1,c.reverse (c.both m.2)⟩
  rintro x y (⟨h,k⟩|⟨h,k⟩)
  · exact .inr ⟨congrArg N h,c.iso _ _ k⟩
  exact .inl ⟨congrArg N h,c.iso _ _ k⟩

theorem atRoot (x : W × W) (f : c.fibre (row false 0 0) x) :
    x=(c.h false 0,c.h false 0) ∨ inv N x=(c.h false 0,c.h false 0) := by
  rcases f.2 with ⟨e,rfl|rfl⟩ <;> cases e <;> simp [inv,neg,tile,key,row,other,c.flip]

theorem atOther (x : W × W) (f : c.fibre (row true 0 0) x) : inv N x=x := by
  rcases f.2 with ⟨e,rfl|rfl⟩ <;> cases e <;> simp [inv,neg,tile,key,row,other,c.flip]

def Cycle (T : W → W → Prop) (N : W → W) :=
  ∃ s u v, s.Nodup ∧ Transversal (fun x => x∈s) (equiv N) ∧
      Route (edge T) u s v ∧ edge T v u

include c in
theorem cycle (pos : 0<D) (ev : D%2=0) : Cycle T N := by
  obtain ⟨l,b,d,all,r,seam⟩ := signedCycle D pos ev
  have start : c.fibre (row false 0 0) (c.h false 0,c.h false 0) :=
    ⟨.inl ⟨pos,by simp [row];omega⟩,false,.inl rfl⟩
  have otherMem : row true 0 0 ∈ l := (all _).mpr (.inl ⟨pos,by simp [row];omega⟩)
  have g := guard r (fun i => (all i).mp)
  have h := closed c.move g ⟨seam,start.1⟩ start
  obtain ⟨s,v,t,last⟩ := h (by
    intro x k
    rcases c.atRoot x k with e|e
    · exact .inl e
    exact .inr ⟨_,_,c.invert,otherMem,c.atOther,e⟩)
  have sp : Separate c.fibre l (equiv N) := by
    intro i _ j _ x y f k z
    have w := c.equivHas f z
    exact Ring.inj f.1 k.1 (c.compare (Ring.valid f.1) (Ring.valid k.1) w.2 k.2)
  obtain ⟨ns,us⟩ := t.unique (fun _ => .inl rfl) d sp
  refine ⟨s,_,_,ns,⟨?_,fun _ _ x y => us _ x _ y⟩,t.route,last⟩
  intro x
  obtain ⟨i,p⟩ := c.coversAll x
  obtain ⟨y,a,b⟩ := t.visit ((all i).mpr p.1)
  exact ⟨y,a,c.same p.2 b.2⟩
end Chart
end Eight.Halves

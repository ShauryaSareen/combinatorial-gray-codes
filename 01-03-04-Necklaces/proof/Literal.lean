import Necklaces

/-! A second statement interface using finite digit types and explicit quantifiers. -/
namespace W1
variable {n b : Nat} {h : 0<n}
abbrev Letters (n b : Nat) := Fin n → Fin b
def SameNecklace (h : 0<n) (x y : Letters n b) :=
  ∃ k : Fin n, ∀ i : Fin n, x i=y ⟨(k.val+i.val)%n,Nat.mod_lt _ h⟩
def UnitChange (x y : Letters n b) :=
  ∃ i, ((x i).val+1=(y i).val ∨ (y i).val+1=(x i).val) ∧ ∀ j, j≠i → x j=y j

def HasGrayPath (h : 0<n) (b : Nat) :=
  ∃ l : List (Letters n b), l.Nodup ∧
    (∀ w, ∃ y∈l, SameNecklace h w y ∧ ∀ z∈l, SameNecklace h w z → z=y) ∧
    ∀ x y u v, l=u++x::y::v → UnitChange x y

def val (x : Letters n b) : W n := fun i => (x i).val

theorem val_ok (x : Letters n b) : V n (b-1) (val x) :=
  fun i => ⟨by unfold val;have := (x i).isLt;omega,fun _ => trivial⟩

theorem rel {x y : Letters n b} : SameNecklace h x y ↔ RR h (val x) (val y) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k.val,funext (fun i => congrArg Fin.val (e i))⟩
  rintro ⟨k,e⟩
  rw [←rot_red h k] at e
  exact ⟨⟨k%n,Nat.mod_lt _ h⟩,fun i => Fin.ext (congrFun e i)⟩

theorem unit {x y : Letters n b} : UnitChange x y ↔ Step (val x) (val y) := by
  constructor
  · rintro ⟨i,e|e,r⟩
    · exact .inl ⟨i,e.symm,fun j t => congrArg Fin.val (r j t)⟩
    exact .inr ⟨i,e.symm,fun j t => congrArg Fin.val (r j t).symm⟩
  rintro (⟨i,e,r⟩|⟨i,e,r⟩)
  · exact ⟨i,.inl e.symm,fun j t => Fin.ext (r j t)⟩
  exact ⟨i,.inr e.symm,fun j t => Fin.ext (r j t).symm⟩

theorem Road.walk {I : Type} {E : I → I → Prop} {s t l} (r : Road E s t l) : DD.Walk E l := by
  induction r with
  | one =>
    intro x y u v g
    have := congrArg List.length g;simp at this;omega
  | @cons a b c l e r ih =>
    intro x y u v g
    cases u with
    | nil =>
      have h := List.cons.inj g
      have t : b=y := by
        cases r <;> exact (List.cons.inj h.2).1
      rw [←h.1,←t];exact e
    | cons d u => exact ih _ _ _ _ (List.cons.inj g).2

theorem walked {I : Type} {E : I → I → Prop} {l : List I} (r : DD.Walk E l) (ne : l≠[]) :
    ∃ s t, Road E s t l := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => exact ⟨_,_,.one _⟩
    | cons j l =>
      obtain ⟨s,t,h⟩ := ih (fun x y u v e => r _ _ (i::u) v (by simp [e])) (by simp)
      have g : s=j := by cases h <;> rfl
      rw [g] at h;exact ⟨_,_,.cons (r i j [] l rfl) h⟩

theorem literal_iff (p : 2≤b) : HasGrayPath h b ↔ Listing h b := by
  let f := fun x : W n => fun i => (⟨x i % b,Nat.mod_lt _ (by omega)⟩ : Fin b)
  have ok : ∀ x, V n (b-1) x → val (f x)=x := by
    intro x v
    funext i
    exact Nat.mod_eq_of_lt (by have := (v i).1;omega)
  constructor
  · rintro ⟨l,d,c,r⟩
    have m : ∀ x∈l, ∀ y∈l, SameNecklace h x y → x=y := by
      intro x a y b e
      obtain ⟨w,_,_,t⟩ := c x
      have g : SameNecklace h x x := rel.mpr ⟨0,by funext i;simp [rot,sh_id]⟩
      exact (t _ a g).trans (t _ b e).symm
    have ne : l≠[] := by
      intro e; obtain ⟨_,v,_⟩ := c (f (K 0));simp [e] at v
    obtain ⟨s,t,j⟩ := walked r ne
    have path : Tour (fun _ => True) (SameNecklace h) UnitChange s t := by
      refine ⟨l,j,fun _ _ => trivial,d.imp_of_mem (fun a b ne g => ne (m _ a _ b g)),?_⟩
      intro w _;obtain ⟨y,e,z,_⟩ := c w;exact ⟨y,e,z⟩
    refine ⟨_,_,path.map val (fun x _ => val_ok x) (fun _ _ _ _ => rel.mpr)
      (fun _ _ _ _ => unit.mp) ?_⟩
    intro w v
    exact ⟨f w,trivial,fun y _ a => by have := rel.mp a; rwa [ok _ v] at this⟩
  rintro ⟨s,t,path⟩
  have path' : Tour (fun _ => True) (SameNecklace h) UnitChange (f s) (f t) := by
    apply path.map f (fun _ _ => trivial)
    · intro x y a b r
      have := rel.mp r; rwa [ok _ a,ok _ b] at this
    · intro x y a b r
      apply unit.mpr; rwa [ok _ a,ok _ b]
    intro w _
    exact ⟨val w,val_ok w,fun y v r => rel.mpr (by rwa [ok _ v])⟩
  obtain ⟨l,r,_,d,c⟩ := path'
  refine ⟨l,d.imp (fun e g => e (rel.mpr ⟨0,by rw [g];funext i;simp [rot,sh_id]⟩)),?_,r.walk⟩
  intro w
  obtain ⟨y,v,t⟩ := c w trivial
  refine ⟨y,v,t,?_⟩
  intro z m g
  have pair : ∀ a∈l, ∀ b∈l, SameNecklace h a b → a=b := by
    clear r c v m
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp d
      intro x mx y my e
      rcases List.mem_cons.mp mx with rfl|x' <;> rcases List.mem_cons.mp my with rfl|y'
      · rfl
      · exact (a _ y' e).elim
      · exact (a _ x' (rel.mpr (RR.rev _ (rel.mp e)))).elim
      exact ih (fun _ _ => trivial) b _ x' _ y' e
  apply pair _ m _ v;apply rel.mpr
  obtain ⟨k,a⟩ := RR.rev _ (rel.mp g)
  obtain ⟨j,u⟩ := rel.mp t
  exact ⟨j+k,by rw [a,u,rot_add]⟩

theorem literal_classification (h : 0<n) (p : 2≤b) :
    HasGrayPath h b ↔ n%2=1 ∨ (n=2 ∧ b=2) :=
  (literal_iff p).trans (classification h p)
end W1

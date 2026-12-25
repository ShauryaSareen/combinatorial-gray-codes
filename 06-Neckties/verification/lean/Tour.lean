import Rings
namespace Eight.Ring
variable {D : Nat} {E : V → V → Prop}

theorem parts (h : Links E D) (b : Bool) (k : Nat) (hk : 0<k) (le : 2*k≤D) :
    Bundle E D (fun v => v.1=b ∧ v.2.1<2*k ∧ v.2.2<2*D)
      (row b 0) (row b (2*k-1)) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      exact (single (r:=0) h rfl (by omega) b).as (by simp)
    have f := ih (by omega) (by omega)
    have g := single (r:=2*k) h (by omega) (by omega) b
    have j : ∀ i, i<D → E (row b (2*k-1) i) (row b (2*k) i) := by
      intro i hi
      have t := h.up b (2*k-2) i (by omega) (by omega) hi
      rwa [show 2*k-2+1=2*k-1 by omega,show 2*k-2+2=2*k by omega] at t
    rw [show 2*(k+1)-1=2*k+1 by omega]
    refine (f.compose g ?_ j).as ?_
    · rintro x ⟨_,a,_⟩ ⟨_,c,_⟩;omega
    intro v
    by_cases e : v.1=b <;> simp [e] <;> omega

theorem finalRow (E : V → V → Prop) (D : Nat) (b : Bool) :
    Bundle E D (fun v => v.1=b ∧ v.2.1=D ∧ v.2.2<D)
      (fun j => row b D ((j+b.toNat)%D)) (row b D) b.toNat := by
  refine ⟨fun i v => v=row b D ((i+b.toNat)%D), fun i _ => .pt _,?_,?_⟩
  · rintro ⟨a,d,j⟩
    simp only [row,Prod.mk.injEq]
    constructor
    · rintro ⟨i1,i2,g⟩;subst a;subst d
      cases b
      · exact ⟨j,g,rfl,rfl,(Nat.mod_eq_of_lt g).symm⟩
      by_cases y : j=0
      · subst j
        exact ⟨D-1,by omega,rfl,rfl,by simp [Nat.sub_add_cancel (show 1≤D by omega)]⟩
      exact ⟨j-1,by omega,rfl,rfl,by simp [Nat.sub_add_cancel (show 1≤j by omega),Nat.mod_eq_of_lt g]⟩
    rintro ⟨i,l,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,Nat.mod_lt _ (by omega)⟩
  rintro v i j hi hj rfl f
  simp only [row,Prod.mk.injEq,true_and] at f
  have eq := congrArg (fun a => (a+(D-b.toNat%D))%D) f
  dsimp at eq
  rw [←Nat.add_mod_mod i b.toNat, ←Nat.add_mod_mod j b.toNat,Nat.mod_add_mod,Nat.mod_add_mod,
      Nat.add_assoc,Nat.add_assoc] at eq
  have z : b.toNat%D+(D-b.toNat%D)=D := by have := Nat.mod_lt b.toNat (show D>0 by omega);omega
  rwa [z,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at eq

theorem layer (h : Links E D) (b : Bool) (pos : 0<D) (ev : D%2=0) :
    Bundle E D (fun v => v.1=b ∧ ok D v) (row b 0) (row b D) (D/2+b.toNat) := by
  have s := parts h b (D/2) (by omega) (by omega)
  rw [show 2*(D/2)=D by omega] at s
  apply (s.compose (finalRow E D b) ?_ (h.top b)).as
  · intro v;unfold ok;exact and_or_left.symm
  rintro v ⟨_,j,_⟩ ⟨_,l,_⟩;omega

theorem ringCycle (h : Links E D) (pos : 0<D) (ev : D%2=0) :
    ∃ v, Span E (ok D) (row false 0 0) v ∧ E v (row false 0 0) := by
  have q := (layer h false pos ev).compose (layer h true pos ev)
    (by rintro x ⟨g,_⟩ ⟨f,_⟩;simp_all) (h.cross false)
  have w := q.as (B:=ok D) (by intro v;cases z : v.1 <;> simp)
  exact w.close pos (by simp;omega) (h.cross true)

theorem ringListing (h : Links E D) (pos : 0<D) (ev : D%2=0) :
    ∃ l v, l.Nodup ∧ (∀ x, x∈l ↔ ok D x) ∧ DD.Route E (row false 0 0) l v ∧ E v (row false 0 0) := by
  obtain ⟨v,p,e⟩ := ringCycle h pos ev
  obtain ⟨l,a,b,c⟩ := p.list
  exact ⟨l,v,a,b,c,e⟩
end Eight.Ring

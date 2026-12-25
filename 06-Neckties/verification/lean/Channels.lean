import Span
namespace Eight
variable {V : Type} {E : V → V → Prop} {d k l : Nat}
    {A B : V → Prop} {a b c e : Nat → V}

/-- Disjoint strings covering A. The string at input i exits at i+k modulo d. -/
def Bundle (E : V → V → Prop) (d : Nat) (A : V → Prop) (a b : Nat → V) (k : Nat) :=
  ∃ P : Nat → V → Prop,
    (∀ i, i<d → Span E (P i) (a i) (b ((i+k)%d))) ∧
    (∀ v, A v ↔ ∃ i, i<d ∧ P i v) ∧
    (∀ v i j, i<d → j<d → P i v → P j v → i=j)

theorem Bundle.as (p : Bundle E d A a b k) (g : ∀ x, A x ↔ B x) :
    Bundle E d B a b k := (funext fun x => propext (g x)) ▸ p

private theorem cancel (i j k d : Nat) (hi : i<d) (hj : j<d)
    (e : (i+k)%d=(j+k)%d) : i=j := by
  have h := congrArg (fun x => (x+(d-k%d))%d) e
  dsimp at h
  rw [←Nat.add_mod_mod i k, ←Nat.add_mod_mod j k,Nat.mod_add_mod,Nat.mod_add_mod,
      Nat.add_assoc,Nat.add_assoc] at h
  have z : k%d+(d-k%d)=d := by have := Nat.mod_lt k (show d>0 by omega);omega
  rwa [z,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h

theorem Bundle.compose (p : Bundle E d A a b k) (q : Bundle E d B c e l)
    (sep : ∀ v, A v → B v → False) (join : ∀ i, i<d → E (b i) (c i)) :
    Bundle E d (fun x => A x ∨ B x) a e (k+l) := by
  obtain ⟨P,r,u,z⟩ := p
  obtain ⟨Q,s,v,y⟩ := q
  have dis : ∀ x i j, i<d → j<d → P i x → Q j x → False :=
    fun x i j hi hj f g => sep x ((u _).mpr ⟨i,hi,f⟩) ((v _).mpr ⟨j,hj,g⟩)
  refine ⟨fun i x => P i x ∨ Q ((i+k)%d) x,?_,?_,?_⟩
  · intro i hi
    have h := Nat.mod_lt (i+k) (show d>0 by omega)
    rw [←Nat.add_assoc,←Nat.mod_add_mod]
    exact (r i hi).add (join _ h) (s _ h) (fun x => dis x _ _ hi h)
  · intro x
    simp only [u,v]
    constructor
    · rintro (⟨i,hi,g⟩|⟨j,hj,g⟩)
      · exact ⟨i,hi,.inl g⟩
      have pos : 0<d := by omega
      have eq : (((j+(d-k%d))%d)+k)%d = j := by
        rw [Nat.mod_add_mod,←Nat.add_mod_mod _ k,Nat.add_assoc]
        have t : d-k%d+k%d=d := by have := Nat.mod_lt k pos;omega
        rw [t,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
      exact ⟨(j+(d-k%d))%d,Nat.mod_lt _ pos,.inr (by rw [eq];exact g)⟩
    rintro ⟨i,hi,g|g⟩
    · exact .inl ⟨i,hi,g⟩
    exact .inr ⟨_,Nat.mod_lt _ (by omega),g⟩
  intro x i j hi hj
  have h := Nat.mod_lt (i+k) (show d>0 by omega)
  have t := Nat.mod_lt (j+k) (show d>0 by omega)
  rintro (r|r) (s|s)
  · exact z x i j hi hj r s
  · exact (dis x _ _ hi t r s).elim
  · exact (dis x _ _ hj h s r).elim
  exact cancel _ _ _ _ hi hj (y x _ _ h t r s)

theorem Bundle.close (p : Bundle E d A a b k) (pos : d>0) (rot : k=d+1)
    (join : ∀ i, i<d → E (b i) (a i)) :
    ∃ v, Span E A (a 0) v ∧ E v (a 0) := by
  obtain ⟨P,r,u,z⟩ := p
  have s : ∀ i, i<d → Span E (P i) (a i) (b ((i+1)%d)) := by
    intro i h
    have t := r _ h
    rwa [rot,Nat.add_comm d 1,←Nat.add_assoc,Nat.add_mod_right] at t
  have chain : ∀ j, j<d →
      Span E (fun v => ∃ i, i≤j ∧ P i v) (a 0) (b ((j+1)%d)) := by
    intro j
    induction j with
    | zero => intro h;exact (s 0 h).as (by simp)
    | succ j ih =>
      intro h
      have f := ih (by omega)
      rw [Nat.mod_eq_of_lt h] at f
      apply (f.add (join _ h) (s _ h) ?_).as
      · intro v; constructor
        · rintro (⟨i,g,l⟩|y)
          · exact ⟨i,by omega,l⟩
          exact ⟨j+1,Nat.le_refl _,y⟩
        rintro ⟨i,g,l⟩
        by_cases e : i=j+1
        · exact .inr (e ▸ l)
        exact .inl ⟨i,by omega,l⟩
      rintro v ⟨i,g,l⟩ y
      have e := z v i _ (by omega) h l y
      omega
  have t := chain (d-1) (by omega)
  rw [Nat.sub_add_cancel pos,Nat.mod_self] at t
  refine ⟨_,t.as ?_,join 0 pos⟩
  intro v;rw [u]
  exact exists_congr fun i => and_congr_left fun _ => by omega
end Eight

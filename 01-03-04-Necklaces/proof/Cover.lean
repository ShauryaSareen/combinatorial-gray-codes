import Rows
open DD Flux
namespace BandFlow
variable {n r : Nat} {hn : 0<n} {x y : Word n}

theorem distinctReps {V U : Type} (f : V → U) (l : List V) :
    ∃ t : List V, t ⊆ l ∧ (t.map f).Nodup ∧ l.map f ⊆ t.map f := by
  classical
  induction l with
  | nil => exact ⟨[],List.Subset.refl _,by simp,List.Subset.refl _⟩
  | cons a l ih =>
    obtain ⟨t,s,h,b⟩ := ih
    by_cases m : f a ∈ t.map f
    · refine ⟨t,fun {_} k => List.mem_cons_of_mem _ (s k),h,?_⟩
      intro u p
      rw [List.map_cons] at p
      rcases List.mem_cons.mp p with rfl|p
      · exact m
      · exact b p
    refine ⟨a::t,?_,by rw [List.map_cons];exact List.nodup_cons.mpr ⟨m,h⟩,?_⟩
    · intro u p
      exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (fun q => s q))
    · rw [List.map_cons,List.map_cons]
      intro u p
      exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (fun q => b q))

theorem parts (hn : 0<n) (r : Nat) :
    ∃ A B : List (Word n), Spans hn r (A++B) ∧
      (∀ a ∈ A, weight a%2=0) ∧ (∀ b ∈ B, weight b%2=1) := by
  classical
  let l := ((List.range (2^n)).map (Check.bits n)).filter (fun x => decide (band r x))
  have ok (x : Word n) : x∈l ↔ band r x := by
    constructor
    · intro m;exact of_decide_eq_true (List.mem_filter.mp m).2
    intro u
    exact List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨Check.enc hn x,List.mem_range.mpr (Check.unpack _ _).1,Check.inverse _ _⟩,decide_eq_true u⟩
  obtain ⟨t,s,h,g⟩ := distinctReps (rep hn) l
  let A := t.filter (fun a => decide (weight a%2=0))
  let B := t.filter (fun a => decide (weight a%2=1))
  have a (x : Word n) : x∈A ↔ x∈t ∧ weight x%2=0 := by simp [A]
  have b (x : Word n) : x∈B ↔ x∈t ∧ weight x%2=1 := by simp [B]
  have ab (x : Word n) : x∈A++B ↔ x∈t := by
    rw [List.mem_append,a,b]; have : weight x%2=0 ∨ weight x%2=1 := by omega
    constructor
    · rintro (⟨m,_⟩|⟨m,_⟩) <;> exact m
    intro m;exact this.imp (fun z => ⟨m,z⟩) (fun z => ⟨m,z⟩)
  refine ⟨A,B,⟨?_,fun x m => (ok _).mp (s ((ab _).mp m)),?_⟩,
    fun x m => ((a _).mp m).2,fun x m => ((b _).mp m).2⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨(List.Sublist.map _ (show A.Sublist t from List.filter_sublist)).nodup h,
      (List.Sublist.map _ (show B.Sublist t from List.filter_sublist)).nodup h,?_⟩
    intro x mx y my e
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp mx
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp my
    have i := ((a u).mp m).2
    have j := ((b v).mp k).2
    have := wt_eq e
    omega
  · intro x m
    obtain ⟨u,k,e⟩ := List.mem_map.mp (g (List.mem_map_of_mem (f:=rep hn) ((ok _).mpr m)))
    exact List.mem_map.mpr ⟨u,(ab _).mpr k,e⟩

/-- Every legal edge occurs in at least one simple spanning 2-factor.
Endpoints can be supplied as arbitrary rotated representatives. -/
def Covered (hn : 0<n) (r : Nat) : Prop :=
    ∀ x y : Word n, band r x → band r y → OrbAdj hn x y →
    ∃ A B F, Spans hn r (A++B) ∧ Factor A B (OrbAdj hn) F ∧
      ∃ a b, Link F a b ∧ rep hn a=rep hn x ∧ rep hn b=rep hn y

theorem moveAdj {u v : Word n} (h : OrbAdj hn x y)
    (p : rep hn u=rep hn x) (q : rep hn v=rep hn y) : OrbAdj hn u v := by
  obtain ⟨i,_,rfl⟩ := rep_rel p
  obtain ⟨j,_,rfl⟩ := rep_rel q
  obtain ⟨d,e,k⟩ := h
  rw [rot_add,rot_add] at k
  exact ⟨_,_,k⟩

theorem freeCovered (lo : 7≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (free : ∀ a, band r a → Free hn a) : Covered hn r := by
  obtain ⟨D,w,s⟩ := radial lo odd lr hr
  obtain ⟨A,B,sp,p,q⟩ := parts hn r
  obtain ⟨l,c,k,e⟩ := bandMatrix s sp free p q
  have throughAB (a : Word n) (m : a∈A) (b : Word n) (t : b∈B) (g : OrbAdj hn a b) :=
    matrixThrough (G:=OrbAdj hn) (nodup_map sp.1) s.pos l c k
      (fun v i u j => (e v i u j).mp) m t ((e a m b t).mpr g)
  intro x y bx by' xy
  obtain ⟨a,ma,ax⟩ := List.mem_map.mp (sp.2.2 x bx)
  obtain ⟨b,mb,byy⟩ := List.mem_map.mp (sp.2.2 y by')
  have ab := moveAdj xy ax byy
  have step := wt_step ab
  rcases List.mem_append.mp ma with i|i <;> rcases List.mem_append.mp mb with j|j
  · have := p _ i;have := p _ j;omega
  · obtain ⟨F,m,h⟩ := throughAB _ i _ j ab
    exact ⟨A,B,F,sp,h,a,b,.inl m,ax,byy⟩
  · obtain ⟨F,m,h⟩ := throughAB _ j _ i (OrbAdj.symm _ _ ab)
    exact ⟨A,B,F,sp,h,a,b,.inr m,ax,byy⟩
  · have := q _ i;have := q _ j;omega

theorem primeCovered (lo : 7≤n) (hp : Prime n) (lr : 1≤r) (hr : 2*r<n) :
    Covered (n:=n) (by omega) r := by
  have odd : n%2=1 := by
    by_cases k : n%2=0
    · have := hp.2 2 (Nat.dvd_of_mod_eq_zero k)
      omega
    omega
  exact freeCovered lo odd lr hr (fun _ u => primeFree hp lr u)
end BandFlow

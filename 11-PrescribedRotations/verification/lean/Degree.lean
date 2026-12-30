import Forced
open DD Flux Orbit.Rotation
namespace BandFlow
variable {n r : Nat} {hn : 0<n} {x y z : Word n}
theorem generalCap {S : List (Fin n)} (mem : ∀ d : Fin n, rot hn x d.val=x → d ∈ S) : (hits hn x y).length ≤ max 2 S.length := by
  by_cases g : hits hn x y=[]
  · simp [g]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ g
  let u (i : Fin n) := marker (x a) (x i)
  have lift (b : Fin n) (h : x b=x a) (i : Fin n) :
      u i + pulse b i=marker (x a) (changeBit x b i) := by
    by_cases t : i=b
    · subst i;cases q : x a <;> simp [u,marker,changeBit,pulse,h,q]
    simp [pulse,t,changeBit,u]
  have same (b : Fin n) (m : b∈hits hn x y) : ∃ d : Fin n, Moves u (fun i => i+d) a b := by
    have e := (memHits.mp ma).trans (memHits.mp m).symm
    have eq : x b=x a := by
      have l := wt_eq e
      have v := changeWeight x a
      have t := changeWeight x b
      cases ha : x a <;> cases hb : x b <;> simp [ha,hb] at v t ⊢ <;> omega
    obtain ⟨d,l,h⟩ := rep_rel e
    refine ⟨⟨d,l⟩,fun i => ?_⟩
    rw [lift a rfl,lift b eq,←h]
    simp only [rot,Fin.add_def,Nat.add_comm i.val]
  have stab (d : Fin n) (h : ∀ i, u (i+d)=u i) : d ∈ S := by
    have e : rot hn x d.val=x := by
      funext i
      have v := h i
      change marker (x a) (x (i+d))=marker (x a) (x i) at v
      change x ⟨(d.val+i.val)%n,_⟩=x i
      simp only [Nat.add_comm d.val i.val]
      change x (i+d)=x i
      cases q : x a <;> cases t : x (i+d) <;> cases s : x i <;> simp [marker,q,t,s] at v ⊢
    exact mem d e
  exact extensionBound hitsND same stab

theorem periodCap (hn : 0<n) (x : Word n) :
    ∃ k t : Nat, 0<k ∧ n=k*t ∧ Per (stream hn x) k ∧
      (∀ y, (hits hn x y).length ≤ max 2 t) := by
  obtain ⟨k,g⟩ := Per.root (periodic hn x) hn
  obtain ⟨t,q⟩ := g.dvd (periodic hn x)
  have pos := g.1
  refine ⟨k,t,pos,q,g.2.1,?_⟩
  let f : Fin t → Fin n := fun a => ⟨k*a.val, by rw [q];exact Nat.mul_lt_mul_of_pos_left a.isLt pos⟩
  let S := (List.finRange t).map f
  have len : S.length=t := by simp [S]
  intro y
  rw [←len]
  apply generalCap
  intro d e
  obtain ⟨a,u⟩ := g.dvd ((fixed_iff _).mp e)
  have v : a<t := by
    have w := d.isLt
    rw [u,q] at w
    exact Nat.lt_of_mul_lt_mul_left w
  exact List.mem_map.mpr ⟨⟨a,v⟩,List.mem_finRange _,Fin.ext u.symm⟩

theorem available (hr : 2*r<n) (bx : band r x) :
    ∃ L : List (Fin n), L.Nodup ∧ n-r≤L.length ∧
      (r<weight x → weight x<n-r → n≤L.length) ∧ ∀ i∈L, band r (changeBit x i) := by
  let U := List.finRange n
  have len : U.length=n := by simp [U]
  unfold band at *
  by_cases low : weight x=r
  · have sum (l : List (Fin n)) :
        (l.filter x).length+(l.filter (fun i => !(x i))).length=l.length := by
      induction l with
      | nil => rfl
      | cons i l ih => cases h : x i <;> simp [h] <;> omega
    have l := sum U
    change weight x+_=_ at l
    refine ⟨U.filter (fun i => !(x i)),(indices n).filter (fun i => !(x i)),by omega,by omega,?_⟩
    intro i m
    have h : x i=false := by simpa using (List.mem_filter.mp m).2
    have := (changeWeight x i).2 h
    omega
  by_cases high : weight x=n-r
  · refine ⟨_,(indices n).filter x,?_,by omega,?_⟩
    · change _ ≤ weight x;omega
    intro i m
    have := (changeWeight x i).1 (List.mem_filter.mp m).2
    omega
  refine ⟨U,indices n,by omega,by omega,?_⟩
  intro i _
  have := changeWeight x i
  cases h : x i <;> simp [h] at this <;> omega


def AtMostTwo (hn : 0<n) (r : Nat) (x : Word n) :=
  ∃ y z, ∀ u, band r u → OrbAdj hn x u → rep hn u=rep hn y ∨ rep hn u=rep hn z

theorem thin (lo : 9≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (bx : band r x) (only : AtMostTwo hn r x) :
    n=3*r ∧ (weight x=r ∨ weight x=n-r) ∧ Per (stream hn x) 3 := by
  obtain ⟨y,z,o⟩ := only
  obtain ⟨k,t,pos,q,p,h⟩ := periodCap hn x
  obtain ⟨L,nd,lb,interior,m⟩ := available hr bx
  have s : L ⊆ hits hn x y ++ hits hn x z := by
    intro i a
    have e : OrbAdj hn x (changeBit x i) := ⟨0,0,by rw [rot_nil,rot_nil];exact bitEdge _ _ _⟩
    exact List.mem_append.mpr ((o _ (m i a) e).imp memHits.mpr memHits.mpr)
  have u := sizeBound nd s
  rw [List.length_append] at u
  have cy := h y
  have cz := h z
  have big : 2<t := by omega
  have small : k<4 := by
    apply Nat.lt_of_not_ge;intro h'
    have := Nat.mul_le_mul_right t (show 4≤k by omega)
    omega
  have w := repeated p t
  rw [←q,ones_weight] at w
  unfold band at bx
  let a := ones (stream hn x) k
  change weight x=a*t at w
  have loA : 0<a := by
    by_cases j : a=0
    · rw [j,Nat.zero_mul] at w;omega
    omega
  have hiA : a<k := by
    apply Nat.lt_of_not_ge;intro j
    have := Nat.mul_le_mul_right t j
    omega
  have v : k=3 := by
    by_cases j : k=2
    · rw [j] at q;omega
    omega
  rw [v] at q p
  have hw : weight x=t ∨ weight x=2*t := by
    rcases (show a=1 ∨ a=2 by omega) with j|j <;> rw [j] at w <;> omega
  have b : weight x=r ∨ weight x=n-r := by
    by_cases j : weight x=r
    · exact .inl j
    by_cases i : weight x=n-r
    · exact .inr i
    have := interior (by omega) (by omega)
    omega
  exact ⟨by omega,b,p⟩
end BandFlow

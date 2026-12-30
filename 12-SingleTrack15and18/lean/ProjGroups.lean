import ProjExtra
/-! Triple symmetry and selection of families of disjoint invariant classes. -/
namespace Proj
open Net Multiplier
set_option maxHeartbeats 1200000

theorem sums_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i≤g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem list_cap {n d : Nat} {f : Nat → Bool} {p : Nat → Nat}
    (h : ∀ i, i<n → f i → ∃ j, j<d ∧ i=p j) : sum (fun i => (f i).toNat) n ≤ d := by
  let a := fun j i => (decide (i=p j)).toNat
  have u : sum (fun j => sum (a j) n) d ≤ d := by
    apply sumle
    intro j _
    apply unique (fun _ _ => Bool.toNat_le _)
    intro i l _ _ hi hl
    simp at hi hl
    exact hi.trans hl.symm
  rw [swap a] at u
  apply Nat.le_trans _ u
  apply sums_mono
  intro i hi
  cases e : f i with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨j,hj,z⟩ := h i hi e
    exact positive hj (by simp [a,z])

def orbit3 (p : Nat → Nat) (i : Nat) := min i (min (p i) (p (p i)))

theorem orbit3_ok {n : Nat} {p : Nat → Nat}
    (inv : ∀ i, i<n → p (p (p i))=i) :
    (∀ i, i<n → orbit3 p (p i)=orbit3 p i) ∧
    (∀ i, i<n → sum (fun j => (decide (orbit3 p j=orbit3 p i)).toNat) n ≤ 3) := by
  constructor
  · intro i hi
    unfold orbit3
    rw [inv i hi]
    omega
  intro i _
  let u := orbit3 p i
  let f := fun j => if j=0 then u else if j=1 then p u else p (p u)
  apply list_cap (p:=f)
  intro j hj e
  have v : orbit3 p j=u := of_decide_eq_true e
  have mem : j=u ∨ p j=u ∨ p (p j)=u := by rw [←v]; unfold orbit3; omega
  rcases mem with z|z|z
  · exact ⟨0,by decide,by simpa [f] using z⟩
  · exact ⟨2,by decide,by simp [f,←z,inv _ hj]⟩
  · exact ⟨1,by decide,by simp [f,←z,inv _ hj]⟩

theorem third18 {w : Nat → Nat → Bool}
    (sep : ∀ t u, t<262116 → u<262116 → (∀ i, i<18 → w t i=w u i) → t=u)
    (per : ∀ t i, i<18 → w (t+262116) i=w t i)
    (sym : ∀ i, i<18 → ∃ j, j<18 ∧ ∀ t, w (t+87372) i=w t j) : False := by
  have ex (i) : ∃ j, i<18 → j<18 ∧ ∀ t, w (t+87372) i=w t j := by
    by_cases e : i<18
    · obtain ⟨j,hj⟩ := sym i e
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun x => False.elim (e x)⟩
  let p := fun i => Classical.choose (ex i)
  have h (i) (hi : i<18) : p i<18 ∧ ∀ t, w (t+87372) i=w t (p i) :=
    Classical.choose_spec (ex i) hi
  have inv (i) (hi : i<18) : p (p (p i))=i := by
    have pi := h i hi
    have ppi := h (p i) pi.1
    have pppi := h (p (p i)) ppi.1
    apply columns sep (by decide) _ _ pppi.1 hi
    intro t
    rw [←pppi.2,←ppi.2,←pi.2,show t+87372+87372+87372=t+262116 by omega,per _ _ hi]
  obtain ⟨e,b⟩ := orbit3_ok inv
  have u := fixed (k:=6) (by decide) (by decide) sep per (by decide) h e
    (many_of_capacity (by decide) b)
  omega

end Proj
#print axioms Proj.third18

namespace Proj
open Net Multiplier
set_option maxHeartbeats 1200000

theorem outside {n m d : Nat} {M : Nat → Nat → Bool} (small : m*d<n)
    (cap : ∀ j, j<m → sum (fun i => (M j i).toNat) n ≤ d) :
    ∃ i, i<n ∧ ∀ j, j<m → M j i=false := by
  apply Classical.byContradiction
  intro z
  let f := fun j i => (M j i).toNat
  have low (i) (hi : i<n) : 1 ≤ sum (fun j => f j i) m := by
    have v : ∃ j, j<m ∧ M j i=true := by
      apply Classical.byContradiction
      intro q
      exact z ⟨i,hi,fun j hj => Bool.eq_false_iff.mpr (fun h => q ⟨j,hj,h⟩)⟩
    obtain ⟨j,hj,e⟩ := v
    exact positive hj (by simp [f,e])
  have h := sums_le cap
  rw [swap f] at h
  have := sums_ge low
  omega

theorem many_of_pivots {n k : Nat} {c v : Nat → Nat} (hk : 0<k)
    (hv : ∀ j, j<k → v j<n)
    (inj : ∀ j l, j<k → l<k → c (v j)=c (v l) → j=l) :
    Many n k c := by
  intro u _
  have bound (l) (_ : l<k-1) :
      sum (fun j => (decide (c (v j)=c (u l))).toNat) k ≤ 1 := by
    apply unique (fun _ _ => Bool.toNat_le _)
    intro j i hj hi a b
    simp at a b
    exact inj _ _ hj hi (a.trans b.symm)
  obtain ⟨j,hj,h⟩ := outside (by omega) bound
  refine ⟨v j,hv j hj,?_⟩
  intro l hl e
  have := h l hl
  simp [e] at this

/-- Every given nonempty disjoint piece supplies one color. Counting
the indices ensures that the complement supplies one more. -/
theorem pieces18 {m s : Nat} {w : Nat → Nat → Bool} {a : Nat → Nat} {b : Nat → Bool}
    (cases18 : (m=2 ∧ s=324) ∨ (m=2 ∧ s=29124) ∨ (m=4 ∧ s=87372))
    (d : Nat) (tiny : m*d<18)
    (sep : ∀ t u, t<262116 → u<262116 → (∀ i, i<18 → w t i=w u i) → t=u)
    (per : ∀ t i, i<18 → w (t+262116) i=w t i)
    (flip : ∀ t i, i<18 → (w t i != w (t+1) i)=b (t+a i))
    (til : Tiles 18 a b)
    (M : Nat → Nat → Bool)
    (nonempty : ∀ j, j<m → ∃ i, i<18 ∧ M j i)
    (small : ∀ j, j<m → Net.sum (fun i => (M j i).toNat) 18 ≤ d)
    (disj : ∀ j l i, j<m → l<m → i<18 → M j i → M l i → j=l)
    (stable : ∀ t i l, i<18 → l<18 → b (t+a i)=true → b (t+s+a l)=true →
      ∀ j, j<m → M j i=M j l) : False := by
  let c := fun i => enc (fun j => M j i) m
  obtain ⟨x,hx,free⟩ := outside tiny small
  have ex (j) : ∃ i, i<18 ∧ (j<m → M j i) ∧ (¬j<m → i=x) := by
    by_cases e : j<m
    · obtain ⟨i,hi,g⟩ := nonempty j e
      exact ⟨i,hi,fun _ => g,fun n => False.elim (n e)⟩
    · exact ⟨x,hx,fun z => False.elim (e z),fun _ => rfl⟩
  let v := fun j => Classical.choose (ex j)
  have hv (j) : v j<18 ∧ (j<m → M j (v j)) ∧ (¬j<m → v j=x) :=
    Classical.choose_spec (ex j)
  have inj (j l) (hj : j<m+1) (hl : l<m+1) (e : c (v j)=c (v l)) : j=l := by
    have eq : ∀ r, r<m → M r (v j)=M r (v l) := agree _ _ m e
    by_cases zj : j<m
    · have hit := (hv j).2.1 zj
      rw [eq _ zj] at hit
      by_cases zl : l<m
      · exact disj _ _ _ zj zl (hv l).1 hit ((hv l).2.1 zl)
      · rw [(hv l).2.2 zl,free _ zj] at hit; contradiction
    by_cases zl : l<m
    · have hit := (hv l).2.1 zl
      rw [←eq _ zl,(hv j).2.2 zj,free _ zl] at hit; contradiction
    omega
  have many := many_of_pivots (by omega) (fun j _ => (hv j).1) inj
  apply color18 (s:=s) c _ sep per flip til _ many
  · omega
  intro t i j hi hj y z
  exact enc_eq (stable _ _ _ hi hj y z)

end Proj
#print axioms Proj.pieces18

namespace Proj
open Net Multiplier
set_option maxHeartbeats 1200000

theorem many_weighted {n k d : Nat} {c : Nat → Nat} (wt : Nat → Nat)
    (small : (k-1)*d<sum wt n)
    (h : ∀ i, i<n → sum (fun j => if c j=c i then wt j else 0) n ≤ d) :
    Many n k c := by
  intro u hu
  apply Classical.byContradiction
  intro bad
  let f := fun j i => if c i=c (u j) then wt i else 0
  have l (i) (hi : i<n) : wt i ≤ sum (fun j => f j i) (k-1) := by
    have v : ∃ j, j<k-1 ∧ c i=c (u j) := by
      apply Classical.byContradiction
      intro z
      exact bad ⟨i,hi,fun j hj e => z ⟨j,hj,e⟩⟩
    obtain ⟨j,hj,e⟩ := v
    let g := fun l => if l=j then 1 else 0
    have q : sum g (k-1)=1 := by
      apply one hj (by simp [g])
      · intro l _; dsimp [g];split <;> decide
      · intro l _;simp [g]
    have a : sum (fun l => g l*wt i) (k-1) ≤ sum (fun l => f l i) (k-1) := by
      apply sums_mono
      intro l _
      by_cases z : l=j
      · simp [g,f,z,e]
      · simp [g,z]
    rw [sums_scale,q,Nat.one_mul] at a
    exact a
  have r := sums_le (f:=fun j => sum (f j) n) (m:=k-1) (fun j hj => h (u j) (hu j hj))
  rw [swap f] at r
  exact Nat.not_le.mpr small (Nat.le_trans (sums_mono l) r)

/-- Every active class has size at most three and one additional class
absorbs all other indices. Giving active indices weight two makes every
class weigh at most six, so four classes cannot cover the total. -/
theorem triples18 {w : Nat → Nat → Bool} {a : Nat → Nat} {b : Nat → Bool}
    (sep : ∀ t u, t<262116 → u<262116 → (∀ i, i<18 → w t i=w u i) → t=u)
    (per : ∀ t i, i<18 → w (t+262116) i=w t i)
    (flip : ∀ t i, i<18 → (w t i != w (t+1) i)=b (t+a i))
    (til : Tiles 18 a b)
    (S : Nat → Bool) (c : Nat → Nat)
    (cnt : 12 ≤ sum (fun i => (S i).toNat) 18)
    (size : ∀ i, i<18 → S i → sum (fun j => (decide (c j=c i)).toNat) 18 ≤ 3)
    (stable : ∀ t i j, i<18 → j<18 → b (t+a i)=true → b (t+87372+a j)=true →
      S i=S j ∧ (S i → c i=c j)) : False := by
  let col := fun i => if S i then c i+1 else 0
  let wt := fun i => 1+(S i).toNat
  have weight : sum wt 18 = 18+sum (fun i => (S i).toNat) 18 := by
    unfold wt
    rw [Net.add,total (k:=1) (by intros; rfl), Nat.mul_one]
  apply color18 (k:=5) (s:=87372) col (by decide) sep per flip til
  · intro t i j hi hj x y
    obtain ⟨e,z⟩ := stable t i j hi hj x y
    by_cases q : S i
    · simp [col,←e,q,z q]
    · simp [col,←e,q]
  apply many_weighted (d:=6) wt (by omega)
  intro i hi
  cases e : S i with
  | true =>
    have h := Nat.mul_le_mul_right 2 (size i hi e)
    rw [←sums_scale] at h
    apply Nat.le_trans _ h
    apply sums_mono
    intro j _
    cases u : S j <;> by_cases v : c j=c i <;> simp [col,wt,e,u,v]
  | false =>
    have u : sum (fun j => (if col j=col i then wt j else 0)+(S j).toNat) 18 = 18*1 := by
      apply total
      intro j _
      cases z : S j <;> simp [col,wt,e,z]
    rw [Net.add] at u
    omega
end Proj
#print axioms Proj.triples18


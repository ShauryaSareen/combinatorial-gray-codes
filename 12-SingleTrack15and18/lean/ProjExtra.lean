import Projection
import Multiplier

/-! Color-class form of projection loss, and the obstruction from all
fixed vertices of a permutation of the coordinates. -/

namespace Proj
open Net Multiplier
set_option maxHeartbeats 2000000

def Many (n k : Nat) (c : Nat → Nat) :=
  ∀ u : Nat → Nat, (∀ j, j<k-1 → u j<n) → ∃ i, i<n ∧ ∀ j, j<k-1 → c i≠c (u j)

theorem sums_ge {m d : Nat} {f : Nat → Nat}
    (h : ∀ i, i < m → d ≤ f i) : m*d ≤ sum f m := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [sum, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem many_of_capacity {n k d : Nat} {c : Nat → Nat}
    (small : (k-1)*d<n)
    (h : ∀ i, i<n → Net.sum (fun j => (decide (c j=c i)).toNat) n ≤ d) :
    Many n k c := by
  intro u hu
  apply Classical.byContradiction
  intro bad
  let f := fun j i => (decide (c i=c (u j))).toNat
  have l (i) (hi : i<n) : 1 ≤ sum (fun j => f j i) (k-1) := by
    have v : ∃ j, j<k-1 ∧ c i=c (u j) := by
      apply Classical.byContradiction
      intro z
      exact bad ⟨i,hi,fun j hj e => z ⟨j,hj,e⟩⟩
    obtain ⟨j,hj,e⟩ := v
    exact positive hj (by simp [f,e])
  have r := sums_le (f:=fun j => sum (f j) n) (m:=k-1) (fun j hj => h (u j) (hu j hj))
  have z := sums_ge l
  rw [swap f] at r
  omega

theorem pivots {n k : Nat} {c : Nat → Nat} (hn : 0<n) (many : Many n k c) :
    ∃ v : Nat → Nat, (∀ j, j<k → v j<n) ∧
      ∀ j l, j<k → l<k → c (v j)=c (v l) → j=l := by
  suffices p : ∀ m, m≤k → ∃ v : Nat → Nat, (∀ j, j<m → v j<n) ∧
      ∀ j l, j<m → l<m → c (v j)=c (v l) → j=l from p k (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; exact ⟨fun _ => 0, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨v,hv,inj⟩ := ih (by omega)
    let u := fun j => if j<m then v j else 0
    have q (j) (_ : j<k-1) : u j<n := by
      dsimp [u]; split
      · exact hv _ (by omega)
      · assumption
    obtain ⟨i,hi,ne⟩ := many u q
    have neq (j) (hj : j<m) : c i ≠ c (v j) := by
      simpa [u,hj] using ne j (by omega)
    refine ⟨fun j => if j<m then v j else i,?_,?_⟩
    · intro j _; dsimp only; split
      · exact hv _ (by omega)
      · assumption
    · intro j l hj hl e
      by_cases a : j<m <;> by_cases b : l<m <;> simp only [a,b,↓reduceIte] at e
      · exact inj j l a b e
      · exact False.elim (neq j a e.symm)
      · exact False.elim (neq l b e)
      · omega

theorem change_count {n : Nat} {w : Nat → Nat → Bool} {a : Nat → Nat} {b : Nat → Bool}
    (m : Nat → Bool) (flip : ∀ t i, i<n → (w t i != w (t+1) i)=b (t+a i))
    (til : Tiles n a b) (t i : Nat) (hi : i<n) (hit : b (t+a i)=true) :
    changes n m w t = (m i).toNat := by
  obtain ⟨u,_,_,uniqueHit⟩ := til t
  have iu := uniqueHit i hi hit
  subst u
  unfold changes
  cases e : m i with
  | true =>
    apply one hi (by simp [flip t i hi,hit,e])
    · intro j _; split
      · exact Bool.toNat_le _
      · decide
    · intro j hj h
      split at h
      · simp [flip t j hj] at h
        exact (uniqueHit j hj h).symm
      · contradiction
  | false =>
    rw [show Bool.toNat false = n*0 by simp]
    apply total
    intro j hj
    by_cases q : b (t+a j)
    · have z := uniqueHit j hj q
      subst j; simp [e]
    · simp [flip t j hj,q]

theorem colorBound {n k P r s : Nat} {w : Nat → Nat → Bool} {a : Nat → Nat} {b : Nat → Bool}
    (c : Nat → Nat) (hs : P=s*r) (hr : r%2=1)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (per : ∀ t i, i<n → w (t+P) i=w t i)
    (flip : ∀ t i, i<n → (w t i != w (t+1) i)=b (t+a i))
    (til : Tiles n a b)
    (same : ∀ t i j, i<n → j<n → b (t+a i)=true → b (t+s+a j)=true → c i=c j)
    (many : Many n k c) :
    P ≤ 2^k * (2^n / (2^k*r) * r) := by
  obtain ⟨u,hu,_⟩ := til 0
  obtain ⟨v,hv,inj⟩ := pivots (by omega) many
  let m := fun j i => decide (c (v j)=c i)
  apply bound m v hs hr sep per
  · intro j hj
    refine ⟨hv j hj,?_⟩
    intro l hl
    by_cases e : l=j
    · simp [m,e]
    · simp [m,e,show c (v l) ≠ c (v j) from fun x => e (inj l j hl hj x)]
  · intro l _ t
    obtain ⟨i,hi,hit,_⟩ := til t
    obtain ⟨j,hj,hit',_⟩ := til (t+s)
    rw [change_count _ flip til _ _ hj hit', change_count _ flip til _ _ hi hit]
    simp [m,same t i j hi hj hit hit']

theorem color18 {k s : Nat} {w : Nat → Nat → Bool} {a : Nat → Nat} {b : Nat → Bool}
    (c : Nat → Nat) (cases18 : (k=3 ∧ s=324) ∨ (k=3 ∧ s=29124) ∨ (k=5 ∧ s=87372))
    (sep : ∀ t u, t<262116 → u<262116 → (∀ i, i<18 → w t i=w u i) → t=u)
    (per : ∀ t i, i<18 → w (t+262116) i=w t i)
    (flip : ∀ t i, i<18 → (w t i != w (t+1) i)=b (t+a i))
    (til : Tiles 18 a b)
    (same : ∀ t i j, i<18 → j<18 → b (t+a i)=true → b (t+s+a j)=true → c i=c j)
    (many : Many 18 k c) : False := by
  apply forbidden18 (k:=k) (r:=262116/s)
  · rcases cases18 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  apply colorBound c _ _ sep per flip til same many
  all_goals rcases cases18 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end Proj
#print axioms Proj.color18

namespace Proj
open Net
set_option maxHeartbeats 2000000

theorem columns {n P : Nat} {w : Nat → Nat → Bool}
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (dense : 2^n < P*2)
    (i j : Nat) (hi : i<n) (hj : j<n) (same : ∀ t, w t i=w t j) : i=j := by
  by_cases e : i=j
  · assumption
  let alt := fun t (x : Nat) l => if l=i then decide (x=1) else w t l
  have h : sum (fun _ => true.toNat) P * 2 ≤ 2^n := by
    apply box (fun _ => true) (fun t x => enc (alt t x) n) (fun _ _ _ _ => small _ _)
    intro t ht _ x hx u hu _ y hy eq
    have a := agree _ _ _ eq
    have z : w t j=w u j := by simpa [alt,Ne.symm e] using a j hj
    constructor
    · apply sep t u ht hu
      intro l hl
      by_cases el : l=i
      · rw [el,same t,same u,z]
      · simpa [alt,el] using a l hl
    · have b := a i hi
      simp [alt] at b
      omega
  rw [total (k:=1) (by intros; rfl), Nat.mul_one] at h
  omega

theorem pairColors {n k : Nat} {p : Nat → Nat}
    (few : (k-1)*2<n)
    (inv : ∀ i, i<n → p (p i)=i) :
    Many n k (fun i => min i (p i)) := by
  apply many_of_capacity few
  intro i hi
  let f := fun j => (decide (min j (p j)=min i (p i))).toNat
  let g := fun j => if j=i then f j else 0
  let h := fun j => if j=i then 0 else f j
  have b (j) : f j ≤ 1 := Bool.toNat_le _
  have eq (j) (_ : j<n) : f j = g j + h j := by by_cases z : j=i <;> simp [g,h,z]
  change sum f n≤2
  rw [sums_eq eq,Net.add]
  have a : sum g n ≤ 1 := by
    apply unique
    · intro j _; dsimp [g]; split
      · exact b _
      · decide
    · intro j l _ _ hj hl
      dsimp [g] at hj hl
      split at hj <;> split at hl <;> omega
  have u (j) (hj : j<n) (z : h j=1) : j=p i := by
    by_cases q : j=i
    · simp [h,q] at z
    simp [h,f,q] at z
    have s : j=p i ∨ p j=i ∨ p j=p i := by omega
    rcases s with g|g|g
    · exact g
    · rw [←g,inv _ hj]
    · have y := congrArg p g
      rw [inv _ hj,inv _ hi] at y
      contradiction
  have a' : sum h n ≤ 1 := by
    apply unique
    · intro j _; dsimp [h]; split
      · decide
      · exact b _
    · intro j l hj hl z r
      exact (u _ hj z).trans (u _ hl r).symm
  omega

theorem missing {n P m : Nat} {w : Nat → Nat → Bool}
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (v : Nat → Nat → Bool)
    (inj : ∀ t u, t<m → u<m → (∀ i, i<n → v t i=v u i) → t=u)
    (disj : ∀ t u, t<P → u<m → (∀ i, i<n → w t i=v u i) → False) :
    P+m ≤ 2^n := by
  let alt := fun t => if t<P then w t else v (t-P)
  have h : sum (fun _ => true.toNat) (P+m) * 1 ≤ 2^n := by
    apply box (fun _ => true) (fun t _ => enc (alt t) n) (fun _ _ _ _ => small _ _)
    intro t ht _ x hx u hu _ y hy eq
    have a := agree _ _ _ eq
    refine ⟨?_,by omega⟩
    by_cases e : t<P <;> by_cases g : u<P <;> simp only [alt,e,g,↓reduceIte] at a
    · exact sep t u e g a
    · exact False.elim (disj t (u-P) e (by omega) a)
    · exact False.elim (disj u (t-P) g (by omega) (fun i hi => (a i hi).symm))
    · have q := inj (t-P) (u-P) (by omega) (by omega) a
      omega
  rw [total (k:=1) (by intros; rfl), Nat.mul_one,Nat.mul_one] at h
  exact h

/-- A shift by s permuting coordinates preserves the row set. If k colors
are present and invariant under the permutation, all 2^k assignments that
are constant on the colors are absent, because the time shift is free. -/
theorem fixed {n P k s : Nat} {w : Nat → Nat → Bool} {p c : Nat → Nat}
    (hs : 0<s) (lt : s<P)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (per : ∀ t i, i<n → w (t+P) i=w t i)
    (hn : 0<n)
    (h : ∀ i, i<n → p i<n ∧ ∀ t, w (t+s) i=w t (p i))
    (invar : ∀ i, i<n → c (p i)=c i)
    (many : Many n k c) :
    P+2^k ≤ 2^n := by
  classical
  obtain ⟨v,hv,inj⟩ := pivots hn many
  let word := fun (x : Nat) i => decide (∃ j, j<k ∧ c (v j)=c i ∧ x.testBit j=true)
  have read (x j : Nat) (hj : j<k) : word x (v j)=x.testBit j := by
    cases z : x.testBit j with
    | true =>
      apply decide_eq_true
      exact ⟨j,hj,rfl,z⟩
    | false =>
      apply decide_eq_false
      rintro ⟨l,hl,e,y⟩
      have := inj l j hl hj e
      subst l
      rw [z] at y; contradiction
  apply missing sep word
  · intro x y hx hy e
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j<k
    · rw [← read x j hj, ← read y j hj,e _ (hv j hj)]
    · have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hj)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx b),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy b)]
  · intro t x ht _ e
    have q (i) (hi : i<n) : w (t+s) i=w t i := by
      rw [(h i hi).2,e _ (h i hi).1,e _ hi]
      simp [word,invar _ hi]
    by_cases z : t+s<P
    · have := sep _ _ z ht q; omega
    · have y : t+s-P=t := by
        apply sep _ _ (by omega) ht
        intro i hi
        rw [←per _ _ hi,show t+s-P+P=t+s by omega,q _ hi]
      omega

theorem half {n P k s : Nat} {w : Nat → Nat → Bool}
    (hp : P=s+s) (hs : 0<s) (dense : 2^n < P*2) (few : (k-1)*2<n)
    (sep : ∀ t u, t<P → u<P → (∀ i, i<n → w t i=w u i) → t=u)
    (per : ∀ t i, i<n → w (t+P) i=w t i)
    (sym : ∀ i, i<n → ∃ j, j<n ∧ ∀ t, w (t+s) i=w t j) :
    P+2^k ≤ 2^n := by
  have ex (i) : ∃ j, i<n → j<n ∧ ∀ t, w (t+s) i=w t j := by
    by_cases e : i<n
    · obtain ⟨j,hj⟩ := sym i e
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun x => False.elim (e x)⟩
  let p := fun i => Classical.choose (ex i)
  have h (i) (hi : i<n) : p i<n ∧ ∀ t, w (t+s) i=w t (p i) :=
    Classical.choose_spec (ex i) hi
  have inv (i) (hi : i<n) : p (p i)=i := by
    have pi := h i hi
    have ppi := h (p i) pi.1
    apply columns sep dense _ _ ppi.1 hi
    intro t
    rw [←ppi.2,←pi.2, Nat.add_assoc, ←hp,per _ _ hi]
  apply fixed hs (by omega) sep per (by omega) h _ (pairColors few inv)
  intro i hi
  rw [inv i hi,Nat.min_comm]

theorem half18 {w : Nat → Nat → Bool}
    (sep : ∀ t u, t<262116 → u<262116 → (∀ i, i<18 → w t i=w u i) → t=u)
    (per : ∀ t i, i<18 → w (t+262116) i=w t i)
    (sym : ∀ i, i<18 → ∃ j, j<18 ∧ ∀ t, w (t+131058) i=w t j) : False := by
  have h := half (k:=9) (by decide) (by decide) (by decide) (by decide) sep per sym
  omega
end Proj
#print axioms Proj.half18

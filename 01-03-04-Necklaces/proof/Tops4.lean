import Place4
/-! The path neighbour of a deleted word of weight n-2 on the side that is not a last-letter flip.
`t = 1 0 1^b 0 1^{n-3-b}` with `b` even. The listed word just before it is found from
`DD.Blocks.prior` (one flip away) and a comparison of three rotations. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n b i : Nat} {t y c x : W}

/-- letters of a word with zeros exactly at 1, b+2 and i -/
theorem par_t (h : ∀ j, j<n → t j = decide (j≠1 ∧ j≠b+2)) :
    ∀ j, 2≤j → j≤n → (j≤b+2 → P t j = decide (j%2=0)) ∧ (b+2<j → P t j = decide (j%2=1)) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro a l
    by_cases j1 : j=1
    · subst j1
      have h0 := h 0 (by omega); have h1 := h 1 (by omega)
      have : P t 2 = true := by simp [P,h0,h1]
      constructor
      · intro _; simpa using this
      · intro g; omega
    have q := ih (by omega) (by omega)
    have e := h j (by omega)
    rw [P,e]
    by_cases c1 : j≤b+1
    · rw [q.1 (by omega),decide_eq_true (show j≠1 ∧ j≠b+2 by omega)]
      constructor
      · intro _; rcases Nat.mod_two_eq_zero_or_one j with r|r
        · rw [decide_eq_true r,decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false (by omega),decide_eq_true (by omega)]; rfl
      · intro g; omega
    by_cases c2 : j=b+2
    · rw [q.1 (by omega),decide_eq_false (show ¬(j≠1 ∧ j≠b+2) by omega)]
      constructor
      · intro g; omega
      · intro _; rw [Bool.xor_false]; exact decide_eq_decide.mpr (by omega)
    · rw [q.2 (by omega),decide_eq_true (show j≠1 ∧ j≠b+2 by omega)]
      constructor
      · intro g; omega
      · intro _; rcases Nat.mod_two_eq_zero_or_one j with r|r
        · rw [decide_eq_false (by omega),decide_eq_true (by omega)]; rfl
        · rw [decide_eq_true r,decide_eq_false (by omega)]; rfl

/-- where the previous listed word differs from `t` -/
def pivot (n b : Nat) : Nat := if 3*b+5≤n then n-b-2 else b

/-- a three-zero word can only be listed when its first gap is the smallest even one -/
theorem not_big (h : ∀ j, j<n → c j = decide (j≠1 ∧ j≠b+2 ∧ j≠i)) (pc : Per c n) (bc : Big c)
    (ev : b%2=0) (odd : n%2=1) (od : i%2=1) (lo : b+2<i) (hi : i<n) (ne : n≠3*b+3) :
    3*b+5≤n ∧ i≤n-b-2 := by
  have wrap : ∀ j, j<n → c (n+j) = decide (j≠1 ∧ j≠b+2 ∧ j≠i) := fun j l => by rw [pc.atAdd]; exact h j l
  -- parity of c up to b+2 and up to i
  have p0 : ∀ j, 2≤j → j≤b+2 → P c j = decide (j%2=0) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro a l
      by_cases j1 : j=1
      · subst j1; rw [show P c 2 = ((false ^^ c 0) ^^ c 1) from rfl,h 0 (by omega),h 1 (by omega),decide_eq_true (show 0≠1 ∧ 0≠b+2 ∧ 0≠i by omega)]; simp
      rw [P,ih (by omega) (by omega),h j (by omega),decide_eq_true (show j≠1 ∧ j≠b+2 ∧ j≠i by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with r|r
      · rw [decide_eq_true r,decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false (by omega),decide_eq_true (by omega)]; rfl
  have p1 : ∀ j, b+3≤j → j≤i → P c j = decide (j%2=1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro a l
      by_cases j1 : j=b+2
      · subst j1; rw [P,p0 _ (by omega) (by omega),h _ (by omega),decide_eq_false (show ¬(b+2≠1 ∧ b+2≠b+2 ∧ b+2≠i) by omega),Bool.xor_false]
        exact decide_eq_decide.mpr (by omega)
      rw [P,ih (by omega) (by omega),h j (by omega),decide_eq_true (show j≠1 ∧ j≠b+2 ∧ j≠i by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with r|r
      · rw [decide_eq_false (by omega),decide_eq_true (by omega)]; rfl
      · rw [decide_eq_true r,decide_eq_false (by omega)]; rfl
  apply Classical.byContradiction; intro bad
  by_cases g : i-b-3<b
  · -- the middle gap is smaller
    apply bc (b+1)
    refine ⟨i-b-3+2,?_,?_,?_⟩
    · intro j l
      show c j = c (b+1+j)
      rw [h j (by omega),h (b+1+j) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    · show c _ ≠ c (b+1+(i-b-3+2))
      rw [h _ (by omega),h _ (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]; decide
    · rw [p0 _ (by omega) (by omega)]; exact decide_eq_false (by omega)
  by_cases g2 : n-i<b
  · apply bc (i-1)
    refine ⟨n-i+2,?_,?_,?_⟩
    · intro j l
      show c j = c (i-1+j)
      by_cases w : i-1+j<n
      · rw [h j (by omega),h _ w]; exact decide_eq_decide.mpr (by omega)
      · rw [show i-1+j=n+(i-1+j-n) by omega,wrap _ (by omega),h j (by omega)]
        exact decide_eq_decide.mpr (by omega)
    · show c _ ≠ c (i-1+(n-i+2))
      rw [show i-1+(n-i+2)=n+1 by omega,wrap _ (by omega),h _ (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]; decide
    · rw [p0 _ (by omega) (by omega)]; exact decide_eq_false (by omega)
  have g3 : n-i=b := by omega
  apply bc (i-1)
  refine ⟨2*b+3,?_,?_,?_⟩
  · intro j l
    show c j = c (i-1+j)
    by_cases w : i-1+j<n
    · rw [h j (by omega),h _ w]; exact decide_eq_decide.mpr (by omega)
    · rw [show i-1+j=n+(i-1+j-n) by omega,wrap _ (by omega),h j (by omega)]
      exact decide_eq_decide.mpr (by omega)
  · show c _ ≠ c (i-1+(2*b+3))
    rw [show i-1+(2*b+3)=n+(b+2) by omega,wrap _ (by omega),h _ (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]; decide
  · rw [p1 _ (by omega) (by omega)]; exact decide_eq_false (by omega)

/-- **The listed word before `t`.** -/
theorem top_prev (n17 : 17≤n) (odd : n%2=1) (ev : b%2=0) (l : b+3≤n) (ne : n≠3*b+3)
    (pt : Per t n) (bt : Big t) (ht : ∀ j, j<n → t j = decide (j≠1 ∧ j≠b+2))
    (py : Per y n) (by' : Big y) (hy : ∀ j, j<n → y j = decide (j≠1 ∧ j≠b+2 ∧ j≠pivot n b)) :
    OriginalNext n y t := by
  have pv : (3*b+5≤n ∧ pivot n b=n-b-2) ∨ (n<3*b+5 ∧ pivot n b=b) := by unfold pivot; split <;> omega
  have pre : EqP t y (pivot n b) := by
    intro j a; rw [ht j (by omega),hy j (by omega)]; exact decide_eq_decide.mpr (by omega)
  have lt : t ≺ y := by
    refine ⟨pivot n b,pre,?_,?_⟩
    · rw [ht _ (by omega),hy _ (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]; decide
    · have := par_t ht (pivot n b+1) (by omega) (by omega)
      by_cases q : pivot n b+1≤b+2
      · rw [this.1 q]; exact decide_eq_false (by omega)
      · rw [this.2 (by omega)]; exact decide_eq_false (by omega)
  have pn : P t n=true := by
    rw [(par_t ht n (by omega) (by omega)).2 (by omega)]; exact decide_eq_true odd
  rcases DD.Blocks.prior pt bt pn (by omega) odd with all|⟨c,nx,⟨k,kn,kne,oth⟩,_⟩
  · exfalso
    by_cases b0 : b=0
    · have := all 4 (by omega) (by omega)
      rw [(par_t ht 4 (by omega) (by omega)).2 (by omega)] at this; simp at this
    · have := all 3 (by omega) (by omega)
      rw [(par_t ht 3 (by omega) (by omega)).1 (by omega)] at this; simp at this
  have cy : c ≼ y := fun q => nx.gap y py by' lt q
  have same := interval nx.lt.le cy pre
  have kp : pivot n b≤k := by
    apply Nat.le_of_not_lt; intro q; exact kne (same k q).symm
  have hc : ∀ j, j<n → j≠k → c j = decide (j≠1 ∧ j≠b+2) := fun j a e => by rw [oth j a e]; exact ht j a
  have ck : c k = !decide (k≠1 ∧ k≠b+2) := by
    rw [←ht k kn]; revert kne; cases c k <;> cases t k <;> decide
  -- parity of the flip
  have fl : P t (k+1)=false := by
    obtain ⟨j,F⟩ := nx.lt
    have : j=k := by
      rcases Nat.lt_trichotomy j k with q|q|q
      · exact absurd (oth j (by omega) (by omega)).symm F.ne
      · exact q
      · exact absurd (F.eq k q).symm kne
    rw [←this]; exact F.even
  have q := par_t ht (k+1) (by omega) (by omega)
  have kk : k=pivot n b := by
    by_cases a : k≤b+1
    · rw [q.1 (by omega)] at fl
      have := of_decide_eq_false fl; omega
    rw [q.2 (by omega)] at fl
    have od := of_decide_eq_false fl
    have k2 : b+2<k := by omega
    have hh : ∀ j, j<n → c j = decide (j≠1 ∧ j≠b+2 ∧ j≠k) := by
      intro j a
      by_cases e : j=k
      · subst e; rw [ck,decide_eq_true (by omega),decide_eq_false (by omega)]; rfl
      · rw [hc j a e]; exact decide_eq_decide.mpr (by omega)
    by_cases b0 : b=0
    · omega
    have := not_big hh nx.px nx.bx ev odd (by omega) k2 kn ne
    omega
  have e : c=y := by
    apply EqP.all (n:=n) _ nx.px py (by omega)
    intro j a
    by_cases e : j=k
    · subst e
      rw [ck,hy j a,decide_eq_true (by omega),decide_eq_false (by omega)]; rfl
    · rw [hc j a e,hy j a]; exact decide_eq_decide.mpr (by omega)
  exact e ▸ nx

/-- letters from the run list -/
theorem letters_t {hn : 0<n} {o : Nat} (v : Valid n [1,b,1,o]) :
    ∀ j, j<n → strm hn (tagL [1,b,1,o]) j = decide (j≠1 ∧ j≠b+2) := by
  have s := v.sum; simp only [List.sum_cons,List.sum_nil] at s
  have r0 := runs_of (hn:=hn) v (a:=0) (z:=1) (o:=b) (b:=0) (by simp [tens4])
  have r1 := runs_of (hn:=hn) v (a:=0+1+b) (z:=1) (o:=o) (b:=0+b) (by simp [tens4])
  intro j l
  by_cases a : j=0
  · subst a; rw [r0.one]; exact (decide_eq_true (by omega)).symm
  by_cases a1 : j=1
  · subst a1; rw [show 1=0+1 from rfl,r0.zero 1 (by omega) (by omega)]; exact (decide_eq_false (by omega)).symm
  by_cases a2 : j≤b+1
  · have := r0.ones j (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this]; exact (decide_eq_true (by omega)).symm
  by_cases a3 : j=b+2
  · have := r1.zero 1 (by omega) (by omega)
    rw [show 0+1+b+1=j by omega] at this; rw [this]; exact (decide_eq_false (by omega)).symm
  have := r1.ones (j-b-1) (by omega) (by omega)
  rw [show 0+1+b+(j-b-1)=j by omega] at this; rw [this]; exact (decide_eq_true (by omega)).symm
theorem letters_y {hn : 0<n} {g o : Nat} (v : Valid n [1,b,1,g,1,o]) :
    ∀ j, j<n → strm hn (tagL [1,b,1,g,1,o]) j = decide (j≠1 ∧ j≠b+2 ∧ j≠b+g+3) := by
  have s := v.sum; simp only [List.sum_cons,List.sum_nil] at s
  have r0 := runs_of (hn:=hn) v (a:=0) (z:=1) (o:=b) (b:=0) (by simp [tens4])
  have r1 := runs_of (hn:=hn) v (a:=0+1+b) (z:=1) (o:=g) (b:=0+b) (by simp [tens4])
  have r2 := runs_of (hn:=hn) v (a:=0+1+b+1+g) (z:=1) (o:=o) (b:=0+b+g) (by simp [tens4])
  have g0 : 0<g := v.pos g (by simp)
  have b0 : 0<b := v.pos b (by simp)
  intro j l
  by_cases a : j=0
  · subst a; rw [r0.one]; exact (decide_eq_true (by omega)).symm
  by_cases a1 : j=1
  · subst a1; rw [show 1=0+1 from rfl,r0.zero 1 (by omega) (by omega)]; exact (decide_eq_false (by omega)).symm
  by_cases a2 : j≤b+1
  · have := r0.ones j (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this]; exact (decide_eq_true (by omega)).symm
  by_cases a3 : j=b+2
  · have := r1.zero 1 (by omega) (by omega)
    rw [show 0+1+b+1=j by omega] at this; rw [this]; exact (decide_eq_false (by omega)).symm
  by_cases a4 : j≤b+g+2
  · have := r1.ones (j-b-1) (by omega) (by omega)
    rw [show 0+1+b+(j-b-1)=j by omega] at this; rw [this]; exact (decide_eq_true (by omega)).symm
  by_cases a5 : j=b+g+3
  · have := r2.zero 1 (by omega) (by omega)
    rw [show 0+1+b+1+g+1=j by omega] at this; rw [this]; exact (decide_eq_false (by omega)).symm
  have := r2.ones (j-b-g-2) (by omega) (by omega)
  rw [show 0+1+b+1+g+(j-b-g-2)=j by omega] at this; rw [this]; exact (decide_eq_true (by omega)).symm
theorem letters_t0 {hn : 0<n} {o : Nat} (v : Valid n [2,o]) :
    ∀ j, j<n → strm hn (tagL [2,o]) j = decide (j≠1 ∧ j≠0+2) := by
  have s := v.sum; simp only [List.sum_cons,List.sum_nil] at s
  have r0 := runs_of (hn:=hn) v (a:=0) (z:=2) (o:=o) (b:=0) (by simp [tens4])
  intro j l
  by_cases a : j=0
  · subst a; rw [r0.one]; exact (decide_eq_true (by omega)).symm
  by_cases a1 : j≤2
  · have := r0.zero j (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this]; exact (decide_eq_false (by omega)).symm
  have := r0.ones j (by omega) (by omega); rw [Nat.zero_add] at this
  rw [this]; exact (decide_eq_true (by omega)).symm
theorem letters_y0 {hn : 0<n} {g o : Nat} (v : Valid n [2,g,1,o]) :
    ∀ j, j<n → strm hn (tagL [2,g,1,o]) j = decide (j≠1 ∧ j≠0+2 ∧ j≠g+3) := by
  have s := v.sum; simp only [List.sum_cons,List.sum_nil] at s
  have r0 := runs_of (hn:=hn) v (a:=0) (z:=2) (o:=g) (b:=0) (by simp [tens4])
  have r1 := runs_of (hn:=hn) v (a:=0+2+g) (z:=1) (o:=o) (b:=0+g) (by simp [tens4])
  have g0 : 0<g := v.pos g (by simp)
  intro j l
  by_cases a : j=0
  · subst a; rw [r0.one]; exact (decide_eq_true (by omega)).symm
  by_cases a1 : j≤2
  · have := r0.zero j (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this]; exact (decide_eq_false (by omega)).symm
  by_cases a2 : j≤g+2
  · have := r0.ones j (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this]; exact (decide_eq_true (by omega)).symm
  by_cases a3 : j=g+3
  · have := r1.zero 1 (by omega) (by omega)
    rw [show 0+2+g+1=j by omega] at this; rw [this]; exact (decide_eq_false (by omega)).symm
  have := r1.ones (j-g-2) (by omega) (by omega)
  rw [show 0+2+g+(j-g-2)=j by omega] at this; rw [this]; exact (decide_eq_true (by omega)).symm

section
variable {hn : 0<n} {mm h : Nat} {Q P : List (Word n)}
/-- `t` for `b=0` -/
theorem prev0 (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) :
    DD.Link (zw n [2,n-5,1,2]) (zw n [2,n-2]) P := by
  have a := w_zg0 n mm hn n17 o
  have c := w_t0 n mm hn n17 o
  rw [zw_tag hn a.1,zw_tag hn c.1]
  refine near_next pr a.2 c.2 (top_prev (b:=0) n17 (by omega) rfl (by omega) (by omega) (strmPer hn _) c.2.1 (letters_t0 c.1)
    (strmPer hn _) a.2.1 ?_)
  intro j l
  rw [letters_y0 a.1 j l]
  exact decide_eq_decide.mpr (by unfold pivot; split <;> omega)
theorem prevLow (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (h1 : 1≤h) (h2 : 6*h+5≤n) :
    DD.Link (zw n [1,2*h,1,n-5-4*h,1,2*h+2]) (zw n [1,2*h,1,n-2-2*h]) P := by
  have a := (w_tlow n mm h hn n17 o h1 h2).cast (X':=[1,2*h,1,n-5-4*h,1,2*h+2]) (by zeq)
  have c := (w_t n mm h hn n17 o h1 (by omega)).cast (X':=[1,2*h,1,n-2-2*h]) (by zeq)
  rw [zw_tag hn a.1,zw_tag hn c.1]
  refine near_next pr a.2 c.2 (top_prev (b:=2*h) n17 (by omega) (by omega) (by omega) (by omega) (strmPer hn _) c.2.1 (letters_t c.1)
    (strmPer hn _) a.2.1 ?_)
  intro j l
  rw [letters_y a.1 j l]
  exact decide_eq_decide.mpr (by unfold pivot; split <;> omega)
theorem prevHi (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (h1 : 2≤h) (h2 : n≤6*h+1) (h3 : 2*h+3≤n) :
    DD.Link (zw n [1,2*h-2,1,1,1,n-2-2*h]) (zw n [1,2*h,1,n-2-2*h]) P := by
  have a := (w_thi n mm h hn n17 o h1 h2 h3).cast (X':=[1,2*h-2,1,1,1,n-2-2*h]) (by zeq)
  have c := (w_t n mm h hn n17 o (by omega) (by omega)).cast (X':=[1,2*h,1,n-2-2*h]) (by zeq)
  rw [zw_tag hn a.1,zw_tag hn c.1]
  refine near_next pr a.2 c.2 (top_prev (b:=2*h) n17 (by omega) (by omega) (by omega) (by omega) (strmPer hn _) c.2.1 (letters_t c.1)
    (strmPer hn _) a.2.1 ?_)
  intro j l
  rw [letters_y a.1 j l]
  exact decide_eq_decide.mpr (by unfold pivot; split <;> omega)
end
end Board4

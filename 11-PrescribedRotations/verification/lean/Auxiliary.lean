import Boundary
namespace DD
variable {x y z u v w : W} {d m : Nat}

/-- If the second block follows C, a final block preceding A is impossible. -/
theorem noEarlySuffix (h : OriginalNext d x y) (p : P x d=false) (ed : Edge x y d)
    (bw : Big w) (pw : Per w (m+d)) (init : EqP w x d)
    (later : value (R w d) d < value x d) :
    value (R w m) d ≤ value y d := by
  let z := loop d (R w m)
  have ez : EqP (R w m) z d := by
    intro i t
    simp [z,loop,Nat.mod_eq_of_lt t]
  have mz := maxVal bw m d
  rw [init.value_eq,ez.value_eq] at mz
  by_cases e : value z d = value x d
  · have q := (ez.tr (sameVal e)).tr init.sym
    have f := valueSplit q d
    rw [rr, show R w (m+d) = w from pw, q.par,init.par,p] at f
    have a := f.mp (maxVal bw m (d+d))
    simp only [Bool.false_eq_true,↓reduceIte,init.value_eq] at a
    omega
  rw [ez.value_eq]
  apply Nat.le_of_not_lt
  intro g
  have pz : Per z d := loopPer _ _
  obtain ⟨i,hi,win⟩ := boundary h p ed pz ((rank_lt h.py pz h.pos).mp g)
    ((rank_lt pz h.px h.pos).mp (by omega))
  have eq : EqP (R (fun k => if k<d then z k else x (k-d)) i) (R w (m+i)) d := by
    intro k hk
    simp only [R, Nat.add_assoc]
    by_cases t : i+k<d
    · rw [if_pos t];exact (ez _ t).symm
    rw [if_neg t,show m+(i+k)=m+d+(i+k-d) by omega]
    exact (init _ (by omega)).symm.trans (congrFun pw _).symm
  rw [eq.value_eq,←init.value_eq] at win
  exact Nat.not_lt_of_ge (maxVal bw _ _) win

/-- Auxiliary cut criterion. The prefixes differ at the last bit only.
The common tail must dominate possible tails in either cylinder. -/
theorem cutCriterion (m d : Nat) (pu : Per u (m+1+d)) (pv : Per v (m+1+d))
    (bu : Big u) (bv : Big v) (pre : EqP u v m)
    (au : P u (m+1)=true) (av : P v (m+1)=false)
    (tail : EqP (R u (m+1)) (R v (m+1)) d)
    (cap : ∀ w, Per w (m+1+d) → Big w → EqP w u m →
        value (R w (m+1)) d ≤ value (R u (m+1)) d) :
    OriginalNext (m+1+d) u v := by
  have a : value u (m+1) = value v (m+1)+1 := by
    rw [value,value,pre.value_eq,au,av];simp
  have hn : 0<m+1+d := by omega
  refine ⟨hn,pu,pv,bu,bv,(rank_lt pv pu hn).mp ?_,?_⟩
  · exact Nat.lt_of_not_ge (fun ge => by
      have := truncVal ge (show m+1 ≤ m+1+d by omega)
      omega)
  intro w pw bw lo hi
  have l := (rank_lt pv pw hn).mpr lo
  have r := (rank_lt pw pu hn).mpr hi
  have L := truncVal (Nat.le_of_lt l) (show m+1 ≤ m+1+d by omega)
  have H := truncVal (Nat.le_of_lt r) (show m+1 ≤ m+1+d by omega)
  by_cases q : value w (m+1)=value u (m+1)
  · have eq := sameVal q
    have C := cap w pw bw (eq.sub (by omega))
    have A := valueSplit eq.sym d
    rw [au] at A
    exact Nat.not_le_of_lt r (A.mpr (by simpa using C))
  have eq := sameVal (show value w (m+1)=value v (m+1) by omega)
  have C := cap w pw bw ((eq.sub (by omega)).tr pre.sym)
  have A := valueSplit eq d
  rw [eq.par,av] at A
  rw [tail.value_eq] at C
  exact Nat.not_le_of_lt l (A.mpr (by simpa using C))

theorem regularCut (h : OriginalNext d x y) (p : P x d=false) (ed : Edge x y d)
    (pu : Per u (m+1+d)) (pv : Per v (m+1+d)) (bu : Big u) (bv : Big v)
    (pre : EqP u v m) (au : P u (m+1)=true) (av : P v (m+1)=false)
    (tu : EqP (R u (m+1)) y d) (tv : EqP (R v (m+1)) y d)
    (init : EqP u x d) (long : d+d≤m+1)
    (su : value (R u d) d < value x d) (sv : value (R v d) d < value x d) :
    OriginalNext (m+1+d) u v := by
  apply cutCriterion m d pu pv bu bv pre au av (tu.tr tv.sym)
  intro w pw bw ww
  rw [tu.value_eq]
  apply noEarlySuffix h p ed bw pw ((ww.sub (by have := h.pos;omega)).tr init)
  by_cases e : w m = u m
  · rwa [((ww.ext e).tail (show d+d≤m+1 from long)).value_eq]
  have ne : u m ≠ v m := fun a => by rw [(pre.ext a).par,av] at au;contradiction
  have f : w m = v m := by
    cases a : w m <;> cases b : u m <;> cases c : v m <;> simp_all
  rwa [(((ww.tr pre).ext f).tail (show d+d≤m+1 from long)).value_eq]
end DD

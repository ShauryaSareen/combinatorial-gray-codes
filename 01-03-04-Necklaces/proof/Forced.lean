import Narrow
open DD Flux BandFlow
namespace Forced
variable {h : Nat}

def pulse3 : DD.W := fun i => decide (i%3=0)
def base (h : Nat) : Word (3*h) := takeBits (3*h) pulse3
def tip (l : 3≤h) : Word (3*h) := changeBit (base h) ⟨1,by omega⟩
def alt (l : 3≤h) : Word (3*h) := changeBit (base h) ⟨2,by omega⟩

theorem wt (l : 3≤h) : weight (base h)=h := by
  have p : Per pulse3 3 := by
    funext i
    simp [R,pulse3,Nat.add_mod_left]
  have q : Per pulse3 (3*h) := by
    funext i
    simp only [R,pulse3,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [←ones_weight (by omega : 0<3*h),base,periodic_take _ q,repeated p]
  rw [show ones pulse3 3=1 by decide,Nat.one_mul]

theorem tipWeight (l : 3≤h) : weight (tip l)=h+1 := by
  have z : (base h) ⟨1,by omega⟩ = false := by simp [base,takeBits,pulse3]
  exact ((changeWeight _ _).2 z).symm.trans (by rw [wt l])

theorem tipFree (l : 3≤h) : Free (by omega : 0<3*h) (tip l) := by
  intro d t eq
  have test (j : Nat) (w : j<3*h) :
      tip l ⟨j,w⟩=true ↔ j=1 ∨ j%3=0 := by
    by_cases z : j=1
    · subst j;simp [tip,changeBit,base,takeBits,pulse3]
    have ne : (⟨j,w⟩ : Fin (3*h))≠⟨1,by omega⟩ := fun e => z (congrArg Fin.val e)
    simp [tip,changeBit,ne,base,takeBits,pulse3,z]
  have q (j : Nat) (u : j<3*h) (v : j=1 ∨ j%3=0) :
      (d+j)%(3*h)=1 ∨ ((d+j)%(3*h))%3=0 := by
    apply (test _ (Nat.mod_lt _ (by omega))).mp
    exact (congrFun eq ⟨j,u⟩).trans ((test _ u).mpr v)
  have a := q 0 (by omega) (.inr rfl)
  rw [Nat.add_zero,Nat.mod_eq_of_lt t] at a
  have b := q 1 (by omega) (.inl rfl)
  have g : d+1<3*h := by omega
  rw [Nat.mod_eq_of_lt g] at b
  omega

theorem forcedNeighbors (l : 3≤h) {y : Word (3*h)} (m : band h y)
    (e : OrbAdj (by omega : 0<3*h) (base h) y) :
    rep (by omega : 0<3*h) y=rep (by omega) (tip l) ∨
    rep (by omega : 0<3*h) y=rep (by omega) (alt l) := by
  have hn : 0<3*h := by omega
  obtain ⟨k,g⟩ := align e 0
  rw [rot_nil] at g
  obtain ⟨i,t⟩ := bitRecover ((Check.oneEdge _).2 g)
  have low := m.1
  have z : i.val%3 ≠ 0 := by
    intro r
    have p : base h i=true := by simp [base,takeBits,pulse3,r]
    have q := (changeWeight _ _).1 p
    rw [t,wt_rot,wt l] at q;omega
  let d := i.val-i.val%3
  let j : Fin (3*h) := ⟨i.val%3,by omega⟩
  have sj : shift hn d j=i := by
    apply Fin.ext
    change (i.val-i.val%3+i.val%3)%(3*h)=i.val
    rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt i.isLt]
  have c : rot hn (changeBit (base h) i) d=changeBit (base h) j := by
    funext a
    have f : shift hn d a=i ↔ a=j := by
      refine ⟨?_,fun w => w.symm ▸ sj⟩
      intro q
      have x := congrArg (shift hn (3*h-d%(3*h))) (q.trans sj.symm)
      simpa only [shift_cancel] using x
    have b : base h (shift hn d a)=base h a := by
      have u : (d+a.val)%(3*h)%3=a.val%3 := by
        by_cases r : d+a.val<3*h
        · rw [Nat.mod_eq_of_lt r];unfold d;omega
        rw [Nat.mod_eq_sub_mod (show 3*h ≤ d+a.val by omega),Nat.mod_eq_of_lt (show d+a.val-3*h < 3*h by unfold d;omega)]
        unfold d;omega
      simp only [base,takeBits,pulse3,shift,u]
    change changeBit (base h) i (shift hn d a)=_
    simp only [changeBit,f,b]
  have p := congrArg (rep hn) c
  rw [rep_rot,t,rep_rot] at p
  rcases (show i.val%3=1 ∨ i.val%3=2 by omega) with r|r
  · left;rw [p,show j=⟨1,by omega⟩ from Fin.ext r];rfl
  · right;rw [p,show j=⟨2,by omega⟩ from Fin.ext r];rfl


theorem away (l : 3≤h) (x : Word (3*h)) :
    ∃ y : Word (3*h), band h y ∧ OrbAdj (by omega : 0<3*h) (tip l) y ∧
      rep (by omega : 0<3*h) y≠rep (by omega) (base h) ∧
      rep (by omega : 0<3*h) y≠rep (by omega) x := by
  have hn : 0<3*h := by omega
  have u : ∃ i, i ∉ hits hn (tip l) (base h) ∧ i ∉ hits hn (tip l) x := by
    apply Classical.byContradiction
    intro bad
    have sub : List.finRange (3*h) ⊆ hits hn (tip l) (base h) ++ hits hn (tip l) x := by
      intro i _
      by_cases a : i ∈ hits hn (tip l) (base h)
      · exact List.mem_append.mpr (.inl a)
      by_cases b : i ∈ hits hn (tip l) x
      · exact List.mem_append.mpr (.inr b)
      exact False.elim (bad ⟨i,a,b⟩)
    have s := sizeBound (indices _) sub
    rw [List.length_finRange,List.length_append] at s
    have := hitCap (y:=base h) (tipFree l)
    have := hitCap (y:=x) (tipFree l)
    omega
  obtain ⟨i,a,b⟩ := u
  refine ⟨changeBit (tip l) i,?_,⟨0,0,by rw [rot_nil,rot_nil];exact bitEdge _ _ _⟩,
    fun e => a (memHits.mpr e),fun e => b (memHits.mpr e)⟩
  have s := changeWeight (tip l) i
  have := tipWeight l
  unfold band
  cases t : tip l i
  · have := s.2 t;omega
  · have := s.1 t;omega

theorem uniq {U V : Type} {S : List U} {f : U → V} {a b : U}
    (nd : (S.map f).Nodup) (ma : a∈S) (mb : b∈S) (e : f a=f b) : a=b := by
  induction S with
  | nil => cases ma
  | cons x S ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ma with rfl|ma2 <;> rcases List.mem_cons.mp mb with rfl|mb
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,mb,e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,ma2,e⟩))
    · exact ih nd.2 ma2 mb

def Together {n : Nat} (hn : 0<n) (r : Nat) (x y z : Word n) :=
  ∃ (S : List (Word n)) (E : Word n → Word n → Prop),
    Spans hn r S ∧ Regular S E ∧ (∀ a b, E a b → OrbAdj hn a b) ∧
    ∃ u v w, E u v ∧ E u w ∧ rep hn u=rep hn x ∧ rep hn v=rep hn y ∧ rep hn w=rep hn z

theorem incompatible (l : 3≤h) :
    ∃ x y z : Word (3*h), band h x ∧ band h y ∧ band h z ∧
    OrbAdj (by omega : 0<3*h) x y ∧ OrbAdj (by omega : 0<3*h) x z ∧
    rep (by omega : 0<3*h) y ≠ rep (by omega) z ∧
    ¬Together (by omega : 0<3*h) h x y z := by
  have hn : 0<3*h := by omega
  obtain ⟨y,by',xy,yp,_⟩ := away l (base h)
  obtain ⟨z,bz,xz,zp,zy⟩ := away l y
  refine ⟨tip l,y,z,by unfold band;rw [tipWeight l];omega,by',bz,xy,xz,Ne.symm zy,?_⟩
  rintro ⟨S,E,sp,reg,ok,u,v,w,uv,uw,ux,vy,wz⟩
  have bp : band h (base h) := by unfold band;rw [wt l];omega
  obtain ⟨p,mp,pp⟩ := List.mem_map.mp (sp.2.2 _ bp)
  have mu := (reg.1 _ _ uv).1
  have pu : E p u := by
    obtain ⟨a,b,ab,f⟩ := reg.2 p mp
    have g (t : Word (3*h)) (k : E p t) :
        t=u ∨ rep hn t=rep hn (alt l) := by
      have m := (reg.1 _ _ k).2.1
      have j := moveAdj (ok p t k) pp.symm (Eq.refl (rep hn t))
      rcases forcedNeighbors l (sp.2.1 _ m) j with q|q
      · exact .inl (uniq sp.1 m mu (q.trans ux.symm))
      · exact .inr q
    have ea := (f a).mpr (.inl rfl)
    have eb := (f b).mpr (.inr rfl)
    rcases g a ea with q|q
    · exact q ▸ ea
    rcases g b eb with t|t
    · exact t ▸ eb
    exact False.elim (ab (uniq sp.1 (reg.1 _ _ ea).2.1 (reg.1 _ _ eb).2.1 (q.trans t.symm)))
  have pv : p≠v := by intro t;subst v;exact yp (vy.symm.trans pp)
  have pw : p≠w := by intro t;subst w;exact zp (wz.symm.trans pp)
  have wv : w≠v := by intro t;subst w;exact zy (wz.symm.trans vy)
  obtain ⟨a,_,_,j⟩ := other reg pu
  have m := (j v uv).resolve_left (Ne.symm pv)
  have t := (j w uw).resolve_left (Ne.symm pw)
  exact wv (t.trans m.symm)
end Forced

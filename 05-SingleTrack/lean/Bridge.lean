import Sands
namespace Gray06F
open Tracks Gray06D Gray06E
variable {n p k P : Nat} {R : List Nat}

theorem shift (X Y : List Bool) (t : Nat) :
    (Y++X)[t%(X.length+Y.length)]? =
    (X++Y)[(t+X.length)%(X.length+Y.length)]? := by
  rw [←Nat.mod_add_mod]
  generalize e : t%(X.length+Y.length)=i
  by_cases p : 0<X.length+Y.length
  · have l := Nat.mod_lt t p
    by_cases b : i<Y.length
    · rw [Nat.mod_eq_of_lt (show i+X.length<X.length+Y.length by omega),
        List.getElem?_append_left b,List.getElem?_append_right (by omega),Nat.add_sub_cancel]
    rw [Nat.mod_eq_sub_mod (by omega : i+X.length≥X.length+Y.length),
        Nat.mod_eq_of_lt (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega),show i+X.length-(X.length+Y.length)=i-Y.length by omega]
  have x : X=[] := List.eq_nil_of_length_eq_zero (by omega)
  have y : Y=[] := List.eq_nil_of_length_eq_zero (by omega)
  simp [x,y]

theorem stepLoop (h : Walk (loop R)) (p : 0<R.length) (t : Nat) :
    oneFlip (R[t%R.length]'(Nat.mod_lt t p)) (R[(t+1)%R.length]'(Nat.mod_lt _ p))=true := by
  let i := t%R.length
  have l : i<R.length := Nat.mod_lt t p
  have a : i<(steps (loop R)).length := by simp [steps,loop];omega
  have e := h _ (List.getElem_mem a)
  simp only [steps,List.getElem_zip,List.getElem_tail,loop] at e
  rw [List.getElem_append_left l] at e
  have v : (R++[R.headD 0])[i+1]'(by simp;omega) =
      R[(t+1)%R.length]'(Nat.mod_lt _ p) := by
    have eq : (t+1)%R.length=(i+1)%R.length := (Nat.mod_add_mod _ _ _).symm
    by_cases g : i+1<R.length
    · rw [List.getElem_append_left g]
      have r := eq.trans (Nat.mod_eq_of_lt g)
      simp only [r]
    rw [List.getElem_append_right (by omega)]; simp only [show i+1-R.length=0 by omega]
    have r : (t+1)%R.length=0 := by rw [eq,show i+1=R.length by omega,Nat.mod_self]
    simp only [r,List.getElem_cons_zero]
    cases R with
    | nil => simp at p
    | cons x xs => rfl
  rw [v] at e
  exact e

theorem realize (h : RawCycle (FreeWord (ring n)) R) (s : SingleTrack n R) :
    Nonempty (Code n R.length) := by
  have pos : 0<R.length := by cases R with | nil => exact False.elim (h.1 rfl) | cons x xs => simp
  let w := fun t : Nat => R[t%R.length]'(Nat.mod_lt t pos)
  let f := fun t => (w t).testBit 0
  have bd (t) : w t<2^n := by
    have u := ((h.2.2.1 _).mp (List.getElem_mem (Nat.mod_lt t pos))).1
    simpa [ring,Nat.one_shiftLeft] using u
  have col (i) (hi : i<n) : ∃ a, ∀ t, f (t+a)=(w t).testBit i := by
    obtain ⟨X,Y,u,v⟩ := s i hi
    have len : X.length+Y.length=R.length := by simpa [column] using (congrArg List.length u).symm
    refine ⟨X.length,fun t => ?_⟩
    have e := shift X Y t
    rw [len,←v,←u,column,column,List.getElem?_map,List.getElem?_map,
       List.getElem?_eq_getElem (Nat.mod_lt t pos),List.getElem?_eq_getElem (Nat.mod_lt _ pos)] at e
    exact (Option.some.inj e).symm
  let a := fun i => if hi : i<n then Classical.choose (col i hi) else 0
  have eq (i) (hi : i<n) (t) : f (t+a i)=(w t).testBit i := by
    simp only [a,dif_pos hi];exact Classical.choose_spec (col i hi) t
  refine ⟨⟨pos,f,a,by intro t; simp [f,w],?_,?_⟩⟩
  · intro t
    obtain ⟨i,ei⟩ := flip_iff.mp (stepLoop h.2.2.2 pos t)
    have flip (j) : ((w t).testBit j ^^ (w (t+1)).testBit j) = decide (i=j) := by
      rw [←Nat.testBit_xor,←Nat.testBit_two_pow,←ei]
    have il : i<n := by
      by_cases l : i<n
      · exact l
      have high (u) := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bd u)
        (Nat.pow_le_pow_right (by decide : 0<2) (show n≤i by omega)))
      have q := flip i
      simp [high] at q
    refine ⟨i,il,by simp only [change,eq i il,flip,decide_true],?_⟩
    intro j hj e
    simpa only [change,eq j hj,flip,decide_eq_true_eq] using e
  intro t u he
  have same : w t=w u := low_eq (bd _) (bd _) (by
    intro i hi;rw [←eq i hi,←eq i hi];exact he i hi)
  have nd := List.pairwise_iff_getElem.mp h.2.1
  rcases Nat.lt_trichotomy (t%R.length) (u%R.length) with v|v|v
  · exact False.elim (nd _ _ (Nat.mod_lt t pos) (Nat.mod_lt u pos) v same)
  · exact v
  exact False.elim (nd _ _ (Nat.mod_lt u pos) (Nat.mod_lt t pos) v same.symm)

def Optimum (n L : Nat) := Nonempty (Code n L) ∧ ∀ P, Code n P → P≤L

theorem exactNine : Optimum 9 504 := by
  constructor
  · have e : (fromOffsetOne (ring 9) q9 q9W).length = 504 := by decide +kernel
    rw [←e]
    exact realize code9.1 code9.2
  intro P C
  have u := Tracks.oddUpper C (by decide) (by decide)
  have v := Tracks.periodDiv C
  omega

theorem upper (hp : PrimeDiv p) (po : p%2=1) (sands : Sands p k)
    (C : Code (p^k*p) P) : P + 2^(p^k) ≤ 2^(p^k*p) :=
  primePowerUpper hp po (sands_reduction hp sands) C

theorem optimumPower (hp : PrimeDiv p) (po : p%2=1) (sands : Sands p k)
    (hn : 1 < p^k*p) {u : Nat} (hu : u<p^k*p) (unit : Nat.Coprime u (p^k*p))
    {T : List Nat}
    (perm : T.Perm (representatives (ring (p^k*p)) (free (ring (p^k*p))))) (ne : T≠[])
    (lift : Lift (ring (p^k*p)) T u) :
    Optimum (p^k*p) (2^(p^k*p)-2^(p^k)) := by
  obtain ⟨B,h,t,e⟩ := primePowerLift hn hp rfl hu unit perm ne lift
  constructor
  · have b := realize h t
    rw [←e,Nat.add_sub_cancel]
    exact b
  intro P C
  have := upper hp po sands C
  omega

end Gray06F
#print axioms Gray06F.realize
#print axioms Gray06F.exactNine
#print axioms Gray06F.upper
#print axioms Gray06F.optimumPower

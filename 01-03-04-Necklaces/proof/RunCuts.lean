import RunCrit
/-! Cyclic run lists, their canonical reading, and the two kinds of cut.

A cyclic list `C` of pairs (ones, zeros) with a chosen zero run `s` is the Stage 9 notation. `form C s` is
the reading that starts at the last 1 before zero run `s`. `low` clears the last letter, `lowM` clears the
letter before the last one. `form_rot`, `low_flip`, `lowM_flip` say what these do to streams. -/
namespace Opus01
open DD DD.Blocks

def form (C : Runs) (s : Nat) : Runs × Nat :=
  match C.drop s with
  | [] => ([],0)
  | (o,z)::B => ((1,z)::(B++C.take s),o-1)
def bump : Runs → Runs
  | [] => []
  | [(o,z)] => [(o,z+1)]
  | p::q::L => p::bump (q::L)
def low (f : Runs × Nat) : Runs × Nat := if f.2=1 then (bump f.1,0) else (f.1++[(f.2-1,1)],0)
def lowM (f : Runs × Nat) : Runs × Nat := (bump f.1,f.2-1)
/-- the stream of a reading -/
def str (n : Nat) (f : Runs × Nat) : W := runS n f.1 f.2
/-- the stream of the cyclic list itself, read from the beginning of its first ones run -/
def cyc (n : Nat) (C : Runs) : W := loop n (fun i => (RunWords.word C).getD i false)

/-! ### letters -/
def lets (n : Nat) (l : List Bool) : W := loop n (fun i => l.getD i false)
theorem str_lets (n f) : str n f=lets n (RunWords.word f.1++List.replicate f.2 true) := rfl
theorem cyc_lets (n C) : cyc n C=lets n (RunWords.word C) := rfl

theorem lets_rot (hn : 0<n) (a b : List Bool) (h : (a++b).length=n) :
    lets n (b++a)=R (lets n (a++b)) a.length := by
  have key : ∀ l, lets n l=stream hn (RunWords.toWord n l) := fun l => rfl
  rw [key,key,RunWords.rot_swap hn a b h,stream_rot]

/-- `form C s` is the cyclic word read from the last 1 before zero run `s`. -/
theorem form_rot {A B : Runs} {o z : Nat} (o0 : 0<o) (len : RunWords.size (A++(o,z)::B)=n) :
    str n (form (A++(o,z)::B) A.length)=R (cyc n (A++(o,z)::B)) (RunWords.size A+(o-1)) := by
  have e : form (A++(o,z)::B) A.length=((1,z)::(B++A),o-1) := by simp [form]
  have w : RunWords.word (A++(o,z)::B)=
      (RunWords.word A++List.replicate (o-1) true)++(true::List.replicate z false++RunWords.word B) := by
    rw [RunWords.word_append,RunWords.word_cons]
    obtain ⟨o,rfl⟩ : ∃ k, o=k+1 := ⟨o-1,by omega⟩
    simp [RunWords.block,List.replicate_succ']
  have l : ((RunWords.word A++List.replicate (o-1) true)++
      (true::List.replicate z false++RunWords.word B)).length=n := by
    rw [←w,RunWords.runs_length,len]
  have n0 : 0<n := by rw [size_split] at len;omega
  have r := lets_rot n0 _ _ l
  rw [str_lets,cyc_lets,e,w]
  rw [show (RunWords.word A++List.replicate (o-1) true).length=RunWords.size A+(o-1) by
    rw [List.length_append,RunWords.runs_length,List.length_replicate]] at r
  rw [←r]
  congr 1
  rw [RunWords.word_cons,RunWords.word_append]
  simp [RunWords.block]

theorem word_bump : ∀ {L : Runs}, L≠[] → RunWords.word (bump L)=RunWords.word L++[false] := by
  intro L
  induction L with
  | nil => intro h;exact absurd rfl h
  | cons p L ih =>
    intro _
    obtain ⟨o,z⟩ := p
    cases L with
    | nil => simp [bump,RunWords.word,RunWords.block,List.replicate_succ']
    | cons q L => rw [bump,RunWords.word_cons,ih (by simp),RunWords.word_cons (o,z)];simp

theorem lets_flip (u t : List Bool) (b : Bool) (h : (u++b::t).length=n) :
    lets n (u++(!b)::t)=DD.flip (lets n (u++b::t)) n u.length := by
  have l : u.length<n := by simp at h;omega
  funext i
  have q := Nat.mod_lt i (show 0<n by omega)
  by_cases e : i%n=u.length
  · simp [DD.flip,lets,loop,e,Nat.mod_eq_of_lt l,List.getD_eq_getElem?_getD]
  simp only [DD.flip,lets,loop,Nat.mod_mod,if_neg e]
  exact RunWords.diff_one u t (!b) b _ e

theorem low_flip {f : Runs × Nat} (r : RunForm n f.1 f.2) (e : 1≤f.2) :
    str n (low f)=DD.flip (str n f) n (n-1) := by
  obtain ⟨L,e'⟩ := f
  obtain ⟨e',rfl⟩ : ∃ k, e'=k+1 := ⟨e'-1,by simp at e;omega⟩
  have len := r.len
  have w : RunWords.word L++List.replicate (e'+1) true=
      (RunWords.word L++List.replicate e' true)++true::[] := by simp [List.replicate_succ']
  have hl : ((RunWords.word L++List.replicate e' true)++true::[]).length=n := by
    simp [RunWords.runs_length];simp at len;omega
  have k := lets_flip _ _ _ hl
  rw [show (RunWords.word L++List.replicate e' true).length=n-1 by simp at hl ⊢;omega] at k
  rw [str_lets,str_lets,w,←k]
  congr 1
  unfold low
  by_cases c : e'=0
  · subst c;simp [word_bump r.ne]
  simp [c,RunWords.word,RunWords.block]

theorem lowM_flip {f : Runs × Nat} (r : RunForm n f.1 f.2) (e : f.2=2) :
    str n (lowM f)=DD.flip (str n f) n (n-2) := by
  obtain ⟨L,e'⟩ := f
  simp at e;subst e
  have len := r.len
  have hl : (RunWords.word L++true::[true]).length=n := by simp [RunWords.runs_length];simp at len;omega
  have k := lets_flip _ _ _ hl
  rw [show (RunWords.word L).length=n-2 by simp at hl ⊢;omega] at k
  rw [str_lets,str_lets]
  change _=DD.flip (lets n (RunWords.word L++[true,true])) n (n-2)
  rw [←k]
  simp [lowM,word_bump r.ne]

/-! ### consecutive canonical words -/
theorem runS_par {L : Runs} {e : Nat} (r : RunForm n L e) :
    P (runS n L e) n=decide ((RunWords.ones L+e)%2=1) := by
  have len := r.len
  have fin : ∀ (L : Runs) (a c : Nat) (w : W), Fol w a true (flatT L [e+1]) → P w a=decide (c%2=1) →
      P w (a+RunWords.size L)=decide ((c+RunWords.ones L)%2=1) := by
    intro L
    induction L with
    | nil => intro a c w _ h;simpa [RunWords.size,RunWords.ones] using h
    | cons q L ih =>
      obtain ⟨u,v⟩ := q
      intro a c w h p
      obtain ⟨_,g,_,g',f⟩ := h
      have := ih (a+u+v) (c+u) w f (by simpa using runPar (runPar p g) g')
      rw [size_cons,ones_cons]
      rwa [show a+(u+v+RunWords.size L)=a+u+v+RunWords.size L by omega,
        show c+(u+RunWords.ones L)=c+u+RunWords.ones L by omega]
  have F : Fol (runS n L e) 0 true (flatT L [e+1]) := by
    apply fol_flat _ _ r.pos
    · rintro pre o z post rfl j l
      rw [Nat.zero_add];exact r.letter l
    exact ⟨by omega,fun j l => r.last (by omega) (by omega),trivial⟩
  have a := fin L 0 0 _ F rfl
  have b := runPar (b:=true) (x:=e) a (fun j l => r.last (by omega) (by omega))
  rw [Nat.zero_add,←len] at b
  simpa using b

/-- Clearing a 1 whose removal is followed only by `1 0…0` (possibly no zeros) gives the next canonical word:
no canonical word lies strictly between `y ≺ x` that differ exactly at `k`, when `y` has even prefix weight
through `k` and reads `1 0…0` after `k`. -/
theorem innerGap {x y z : W} {k n : Nat} (px : Per x n) (py : Per y n) (pz : Per z n) (kn : k+1<n)
    (pre : EqP y x k) (ne : y k≠x k) (post : ∀ j, k<j → j<n → y j=x j) (ev : P y (k+1)=false)
    (one : y (k+1)=true) (zero : ∀ j, k+1<j → j<n → y j=false) (a : y ≺ z) (b : z ≺ x) : False := by
  have small : ∀ {u v : W} {i : Nat}, Per u n → Per v n → First u v i → i<n := by
    intro u v i pu pv f
    apply Nat.lt_of_not_le;intro l
    have : u=v := EqP.all (f.eq.sub l) pu pv (by omega)
    exact f.ne (by rw [this])
  obtain ⟨i,f⟩ := a
  obtain ⟨j,g⟩ := b
  have i1 := small py pz f
  have j1 := small pz px g
  -- parities of y after k
  have yp : ∀ t, k+1<t → t≤n → P y t=true := by
    intro t
    induction t with
    | zero => intro l;omega
    | succ t ih =>
      intro l m
      by_cases c : t=k+1
      · subst c;rw [P,ev,one];rfl
      rw [P,ih (by omega) (by omega),zero t (by omega) (by omega)];rfl
  have xp : ∀ t, k+1≤t → t≤n → P x t=!P y t := by
    intro t
    induction t with
    | zero => intro l;omega
    | succ t ih =>
      intro l m
      by_cases c : t=k
      · subst c;rw [P,P,pre.par];revert ne;cases P x t <;> cases y t <;> cases x t <;> decide
      rw [P,P,ih (by omega) (by omega),post t (by omega) (by omega)];cases P y t <;> cases x t <;> rfl
  have fo := f.odd
  rcases Nat.lt_trichotomy i k with l|l|l
  · have e : j=i := by
      rcases Nat.lt_trichotomy j i with h|h|h
      · exact absurd ((f.eq j h).symm.trans (pre j (by omega))) g.ne
      · exact h
      exact absurd ((pre i l).trans (g.eq i h).symm) f.ne
    subst e
    rw [g.even] at fo;contradiction
  · subst l
    have zi : z i=x i := by
      have := f.ne;revert this ne;cases y i <;> cases z i <;> cases x i <;> decide
    have ij : i<j := by
      rcases Nat.lt_trichotomy j i with h|h|h
      · exact absurd ((f.eq j h).symm.trans (pre j h)) g.ne
      · subst h;exact absurd zi g.ne
      exact h
    have go := g.odd
    rw [xp _ (by omega) (by omega),yp _ (by omega) (by omega)] at go;contradiction
  have := f.even
  rw [yp _ (by omega) (by omega)] at this;contradiction

/-- last-letter cut: `x` of odd weight, `y` the word with the last letter changed -/
theorem lastNext {x : W} (n1 : 1≤n) (px : Per x n) (bx : Big x) (by' : Big (flip x n (n-1)))
    (o : P x n=true) : OriginalNext n x (flip x n (n-1)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  have e := flipParity (x:=x) (y:=flip x (m+1) m) (n:=m+1)
    ⟨m,by omega,by rw [flipAt x (by omega)];cases x m <;> decide,fun i l q => (flipEq x l q).symm⟩
  refine rawNext px (loopPer _ _) bx by' (flipP x (by omega)) o ?_
  rw [o] at e
  change P (flip x (m+1) m) (m+1)=false
  revert e;cases P (flip x (m+1) m) (m+1) <;> decide

/-- inner cut: here the word with the 1 comes *after* the one without it -/
theorem innerNext {y : W} {k : Nat} (kn : k+1<n) (py : Per y n) (by' : Big y) (bx : Big (flip y n k))
    (ev : P y (k+1)=false) (one : y (k+1)=true) (zero : ∀ j, k+1<j → j<n → y j=false) :
    OriginalNext n (flip y n k) y := by
  have ne : y k≠flip y n k k := by rw [flipAt y (by omega)];cases y k <;> decide
  exact ⟨by omega,loopPer _ _,py,bx,by',flipLt (by omega) ev,
    fun z pz _ a b => innerGap (loopPer _ _) py pz kn (flipP y (by omega)) ne
      (fun j l m => (flipEq y m (by omega)).symm) ev one zero a b⟩
end Opus01

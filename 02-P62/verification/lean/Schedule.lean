import Table
namespace P62
set_option maxHeartbeats 2000000
abbrev score (i : Nat) (l : List Op) := (l.map (delta i)).sum
theorem score_cat (i : Nat) (l m : List Op) : score i (l++m)=score i l+score i m := by
  induction l with
  | nil => simp [score]
  | cons a l ih => simp [score] at *;omega

/-- N=n-1, a rows already used, b the last row in this block. -/
inductive Fits (N b : Nat) : Nat → List Op → Prop where
 | nil {a} : a≤b → Fits N b a []
 | cons {a r x y l} : a<r → r+2≤b → 0<x → x≤N → 0<y → y≤N →
    x≠r → x≠r+1 → y≠r+1 → y≠r+2 →
    (if r%2 ≠ N%2 then x>y else x<y) →
    Fits N b (r+2) l → Fits N b a ((r,x,y)::l)

variable {N a b c h k j t i : Nat} {l m : List Op}
theorem Fits.cat (p : Fits N b a l) (q : Fits N c b m) : Fits N c a (l++m) := by
  have bc : b≤c := by cases q <;> omega
  induction p with
  | nil e =>
    cases q with
    | nil => exact .nil (by omega)
    | cons _ d f g u v w x y z s t => exact .cons (by omega) d f g u v w x y z s t
  | cons e _ f g u v w x y z s _ ih => exact .cons e (by omega) f g u v w x y z s ih

def tile (k t : Nat) : Pair :=
  if t=0 then
    let f := fun (o : Op) => if o.1=3 ∧ o.2.2=2 then (o.1,o.2.1,0) else o
    let v := data k 2
    (v.1.map f, v.2.map f)
  else data k t

def alt (N i : Nat) : Int := if i%2 ≠ N%2 then 1 else -1

def localGoal (k t i : Nat) : Int :=
  (if i=0 then 0 else alt k i) + hit k i + (if k%2=1 then hit 1 i else 0) - hit t i

def valid0 (k : Nat) : Nat → List Op → Bool
  | _, [] => true
  | h, (r,x,y)::tail =>
    h<r && r+2≤k && 1≤x && x≤k && y≤k &&
    x != r && x != r+1 && y != r+1 && y != r+2 &&
    (if r%2 != k%2 then x>y else x<y) && valid0 k (r+2) tail

def passes (k : Nat) (t : Nat) (v : Pair) :=
  ((v.1++v.2).all fun o => o.2.2!=0 || t=0) && valid0 k 0 v.1 && valid0 k 0 v.2 &&
    ((List.range (k+2)).all fun i =>
      score i (v.1++v.2) == (if i≤k then localGoal k t i else 0))

def checks (k : Nat) := (List.range (k+1)).all fun t =>
  (k%2=1 && t=0) || passes k t (tile k t)
theorem cert7 : checks 7 = true := by decide +kernel
theorem cert8 : checks 8 = true := by decide +kernel
theorem cert9 : checks 9 = true := by decide +kernel
theorem cert10 : checks 10 = true := by decide +kernel
theorem cert11 : checks 11 = true := by decide +kernel
theorem cert12 : checks 12 = true := by decide +kernel
theorem cert13 : checks 13 = true := by decide +kernel
theorem cert14 : checks 14 = true := by decide +kernel

theorem localCert (lo : 7≤k) (hi : k≤14) (le : t≤k) (pos : k%2=1 → 0<t) :
    passes k t (tile k t) = true := by
  have p : checks k = true := by
    by_cases e : k=7
    · subst k; exact cert7
    by_cases e : k=8
    · subst k; exact cert8
    by_cases e : k=9
    · subst k; exact cert9
    by_cases e : k=10
    · subst k; exact cert10
    by_cases e : k=11
    · subst k; exact cert11
    by_cases e : k=12
    · subst k; exact cert12
    by_cases e : k=13
    · subst k; exact cert13
    by_cases e : k=14
    · subst k; exact cert14
    omega
  have z := List.all_eq_true.mp p t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
  exact z.resolve_left (by rintro ⟨x,y⟩;omega)

def move (h j : Nat) (o : Op) : Op :=
  (h+o.1,h+o.2.1,if o.2.2=0 then j else h+o.2.2)

theorem translate (u : h+k≤N) (p : (h+k)%2=N%2)
    (v : valid0 k a l=true)
    (ak : a≤k) (ext : ∀ o, o∈l → o.2.2=0 → 0<j ∧ j≤h) :
    Fits N (h+k) (h+a) (l.map (move h j)) := by
  induction l generalizing a with
  | nil => simp [valid0] at v; exact .nil (by omega)
  | cons o l ih =>
    obtain ⟨r,x,y⟩ := o
    simp only [valid0,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at v
    have z := ext (r,x,y) (by simp)
    simp only at z
    have vv : valid0 k (r+2) l=true := v.2
    have recu := ih vv (by omega) (fun o w => ext _ (List.mem_cons_of_mem _ w))
    simp only [List.map_cons,move]
    have w := v.1.2
    split at w <;> simp only [decide_eq_true_eq] at w <;>
      apply Fits.cons <;> first | exact recu | (repeat' first | split | omega)

def loc (h k j i : Nat) := if h<i ∧ i≤h+k then i-h else if i=j then 0 else k+1

theorem shifted (v : valid0 k a l=true) (jh : j≤h) (i : Nat) :
    score i (l.map (move h j)) = score (loc h k j i) l := by
  induction l generalizing a with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨r,x,y⟩ := o
    simp only [valid0,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at v
    have f : ∀ z, z≤k → hit (if z=0 then j else h+z) i = hit z (loc h k j i) := by
      intro z b
      unfold hit loc
      repeat' first | split | omega
    have g : ∀ z, 0<z → z≤k → hit (h+z) i = hit z (loc h k j i) := by
      intro z w b;simpa [show z≠0 by omega] using f z b
    have eq : delta i (move h j (r,x,y)) = delta (loc h k j i) (r,x,y) := by
      simp only [move,delta]
      rw [g x (by omega) (by omega),f y (by omega)]
      rw [show (if h+x<h+r then h+r+1 else h+r) = h+(if x<r then r+1 else r) by split <;> split <;> omega,
          show (if (if y=0 then j else h+y)<h+r+1 then h+r+2 else h+r+1) =
            h+(if y<r+1 then r+2 else r+1) by repeat' first | split | omega]
      rw [g _ (by split <;> omega) (by split <;> omega),g _ (by split <;> omega) (by split <;> omega)]
    have z := ih v.2
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [eq,z]

def piece (N a b i : Nat) : Int :=
  if a<i ∧ i≤b then alt N i + (if N%2=1 then hit 1 i else 0) else 0

def Plan (N a b : Nat) (f : Nat → Int) :=
  ∃ L M, Fits N b a L ∧ Fits N b a M ∧ ∀ i, 0<i → score i L + score i M = f i

theorem tilePlan (lo : 7≤k) (hi : k≤14) (endp : h+k≤N)
    (p : (h+k)%2=N%2) (odd : k%2=1 → h=0)
    (jl : 0<j) (ju : j≤h+k) :
    Plan N h (h+k) (fun i => piece N h (h+k) i + hit (h+k) i - hit j i) := by
  let t := j-h
  let z := if j≤h then j else 0
  have e : z≤h := by unfold z;split <;> omega
  have d := localCert (t:=t) lo hi (by unfold t;omega) (by unfold t;intro o;have := odd o;omega)
  simp only [passes,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at d
  obtain ⟨⟨⟨don,v⟩,w⟩,q⟩ := d
  have ex : ∀ o, o ∈ (tile k t).1++(tile k t).2 → o.2.2=0 → 0<z ∧ z≤h := by
    intro o m y
    have g := don o m
    simp [y] at g
    unfold t at g
    simp [z,show j≤h by omega,jl]
  refine ⟨_,_,translate endp p v (by omega) (fun o a => ex o (List.mem_append_left _ a)),
     translate endp p w (by omega) (fun o a => ex o (List.mem_append_right _ a)),?_⟩
  intro i u
  dsimp only
  rw [shifted v e,shifted w e,←score_cat,q _ (List.mem_range.mpr (show loc h k z i < k+2 by
    unfold loc; repeat' first | split | omega))]
  by_cases g : h<i ∧ i≤h+k
  · rw [loc,if_pos g,if_pos (show i-h≤k by omega),piece,if_pos g,localGoal,
        if_neg (show i-h≠0 by omega)]
    have aa : alt k (i-h)=alt N i := by unfold alt;split <;> split <;> omega
    have bb : hit k (i-h)=hit (h+k) i := by unfold hit;split <;> split <;> omega
    have cc : (if k%2=1 then hit 1 (i-h) else 0)=(if N%2=1 then hit 1 i else 0) := by
      by_cases f : h=0
      · subst h;simp_all only [Nat.zero_add,Nat.sub_zero]
      have g' : k%2≠1 := fun e => f (odd e)
      rw [if_neg g'];unfold hit;split <;> first | rfl | (split <;> omega)
    have dd : hit t (i-h)=hit j i := by unfold hit t;split <;> split <;> omega
    rw [aa,bb,cc,dd];omega
  rw [loc,if_neg g,piece,if_neg g,show hit (h+k) i=0 by unfold hit;split <;> omega]
  by_cases w : i=z
  · have eq : i=j := by unfold z at w;split at w <;> omega
    have tz : t=0 := by unfold t;omega
    simp [w,localGoal,tz,hit,show j=z by omega,show k≠0 by omega]
  rw [if_neg w,if_neg (show ¬k+1≤k by omega)]
  have ne : j≠i := by unfold z at w;split at w <;> omega
  simp [hit,ne]

theorem glue (x : a≤b) (y : b≤c)
    (u : Plan N a b (fun i => piece N a b i + hit b i - hit b i))
    (v : Plan N b c (fun i => piece N b c i + hit c i - hit j i)) :
    Plan N a c (fun i => piece N a c i + hit c i - hit j i) := by
  obtain ⟨l,m,g,h,p⟩ := u
  obtain ⟨l',m',g',h',p'⟩ := v
  refine ⟨_,_,g.cat g',h.cat h',fun i t => ?_⟩
  have z : piece N a b i+piece N b c i=piece N a c i := by
    unfold piece
    split <;> split <;> split <;> omega
  rw [score_cat,score_cat]
  have g1 := p i t;have g2 := p' i t;dsimp only at g1 g2 ⊢;omega

theorem finalBlocks {h : Nat} (j0 : 0<j) (ju : j≤N) (hn : h+8≤N) (p : h%2=N%2) :
    Plan N h N (fun i => piece N h N i + hit N i - hit j i) := by
  by_cases z : N≤h+14
  · have g := tilePlan (k:=N-h) (h:=h) (N:=N) (by omega) (by omega) (by omega)
      (by omega) (by omega) j0 (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at g
  exact glue (b:=h+8) (by omega) (by omega)
    (tilePlan (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (finalBlocks (h:=h+8) j0 ju (by omega) (by omega))
termination_by N-h
decreasing_by omega

theorem schedule (hN : 7≤N) (j0 : 0<j) (ju : j≤N) :
    Plan N 0 N (fun i => piece N 0 N i + hit N i - hit j i) := by
  by_cases s : N≤14
  · simpa only [Nat.zero_add] using
      tilePlan (N:=N) (h:=0) (k:=N) hN s (by omega) (by omega) (by omega) j0 (by omega)
  by_cases o : N%2=0
  · exact finalBlocks j0 ju (by omega) (by omega)
  exact glue (b:=7) (by omega) hN
    (tilePlan (k:=7) (h:=0) (by omega) (by omega) hN (by omega) (by omega) (by omega) (by omega))
    (finalBlocks j0 ju (by omega) (by omega))
end P62

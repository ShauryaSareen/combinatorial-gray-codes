import Leg0
import Leg1
import Leg2
import Leg3
import Leg4
import Leg5
/-! Joining the families: every one of the n-2 chains is a legal alternating run from its source to its sink. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z}

/-! ### The Gray step behind a cut -/
theorem tagL_of (h : Valid n X) {V : List Bool} (e : spell X = V++[true]) : tagL X = true::V := by
  obtain ⟨U,a,b,_⟩ := h.tag
  rw [spell_run] at e
  rw [e] at a
  rw [b,List.append_cancel_right a]

theorem lastO_cons (c d : Nat) : ∀ (X : Z), X ≠ [] → X.length%2=0 → lastO c X = lastO d X
  | [], h, _ => absurd rfl h
  | [_], _, h => by simp at h
  | _::_::_, _, _ => rfl

theorem ones_two {o : Nat} (h : 2≤o) : List.replicate o true = List.replicate (o-2) true ++ [true,true] := by
  obtain ⟨k,rfl⟩ : ∃ k, o=k+2 := ⟨o-2,by omega⟩
  rw [show k+2-2=k by omega,show [true,true]=List.replicate 2 true from rfl,List.replicate_append_replicate]
theorem ones_three {o : Nat} (h : 3≤o) : List.replicate o true = List.replicate (o-3) true ++ [true,true,true] := by
  obtain ⟨k,rfl⟩ : ∃ k, o=k+3 := ⟨o-3,by omega⟩
  rw [show k+3-3=k by omega,show [true,true,true]=List.replicate 3 true from rfl,List.replicate_append_replicate]

theorem spell_clr : ∀ Y : Z, Y.length%2=0 → 2≤lastO 0 Y →
    ∃ V, spell Y = V++[true,true] ∧ spell (clr Y) = V++[false,true]
  | [], _, h => by simp [lastO] at h
  | [_], h, _ => by simp at h
  | [z,o], _, h => by
    simp only [lastO] at h
    refine ⟨List.replicate z false ++ List.replicate (o-2) true,?_,?_⟩
    · simp [spell,ones_two h]
    · unfold clr; split
      · have : o=2 := by omega
        subst this; simp [spell,List.replicate_succ']
      · simp [spell]
  | z::o::a::s, e, h => by
    have e' : (a::s).length%2=0 := by simp at e ⊢; omega
    obtain ⟨V,h1,h2⟩ := spell_clr (a::s) e' (by
      rw [lastO,lastO_cons o 0 _ (by simp) e'] at h; exact h)
    refine ⟨List.replicate z false ++ List.replicate o true ++ V,?_,?_⟩
    · rw [spell,h1]; simp
    · rw [clr,spell,h2]
      · simp
      · simp

theorem spell_clr2 : ∀ Y : Z, Y.length%2=0 → 3≤lastO 0 Y →
    ∃ V, spell Y = V++[true,true,true] ∧ spell (clr2 Y) = V++[false,true,true]
  | [], _, h => by simp [lastO] at h
  | [_], h, _ => by simp at h
  | [z,o], _, h => by
    simp only [lastO] at h
    refine ⟨List.replicate z false ++ List.replicate (o-3) true,?_,?_⟩
    · simp [spell,ones_three h]
    · unfold clr2; split
      · subst o; simp [spell,List.replicate_succ']
      · simp [spell]
  | z::o::a::s, e, h => by
    have e' : (a::s).length%2=0 := by simp at e ⊢; omega
    obtain ⟨V,h1,h2⟩ := spell_clr2 (a::s) e' (by
      rw [lastO,lastO_cons o 0 _ (by simp) e'] at h; exact h)
    refine ⟨List.replicate z false ++ List.replicate o true ++ V,?_,?_⟩
    · rw [spell,h1]; simp
    · rw [clr2,spell,h2]
      · simp
      · simp

theorem gray_clr (hX : Valid n X) (hY : Valid n Y) (e : clr Y = X) (l : 2≤lastO 0 Y) :
    GrayStep (tagL X) (tagL Y) := by
  subst e
  obtain ⟨V,a,b⟩ := spell_clr Y hY.even l
  exact .inl ⟨true::V,by rw [tagL_of (V:=V++[false]) hX (by simp [b])]; simp,
    by rw [tagL_of (V:=V++[true]) hY (by simp [a])]; simp⟩
theorem gray_clr2 (hX : Valid n X) (hY : Valid n Y) (e : clr2 Y = X) (l : 3≤lastO 0 Y) :
    GrayStep (tagL X) (tagL Y) := by
  subst e
  obtain ⟨V,a,b⟩ := spell_clr2 Y hY.even l
  exact .inr ⟨true::V,0,by rw [tagL_of (V:=V++[false,true]) hX (by simp [b])]; simp,
    by rw [tagL_of (V:=V++[true,true]) hY (by simp [a])]; simp⟩
/-- flip in front of `1 0^c`, for the two ends of a deleted weight-2 word -/
theorem gray_mid {z c : Nat} (hX : Valid n [z+1,1,c+1,1]) (hY : Valid n [z,2,c+1,1]) :
    GrayStep (tagL [z+1,1,c+1,1]) (tagL [z,2,c+1,1]) := by
  refine .inr ⟨true::List.replicate z false,c+1,?_,?_⟩
  · rw [tagL_of (V:=List.replicate (z+1) false ++ true::List.replicate (c+1) false) hX (by simp [spell])]
    simp [List.replicate_succ']
  · rw [tagL_of (V:=List.replicate z false ++ true::true::List.replicate (c+1) false) hY (by simp [spell,List.replicate_succ])]
    simp

/-! ### Steps and runs -/
/-- ordinary chain step: both words safe, the cut is a Gray step, the addition before it is legal -/
structure St (hn : 0<n) (p : Z) (e : Z×Z) : Prop where
  lo : Saf hn e.1
  hi : Saf hn e.2
  gray : GrayStep (tagL e.1) (tagL e.2)
  add : OrbAdj hn (zw n p) (zw n e.1)
  step : odds e.1 = odds p + 1
  even : odds e.1 % 2 = 0
  up : odds e.2 = odds e.1 + 1
  floor : 3 ≤ odds e.1
  roof : odds e.2 + 3 ≤ n
/-- the exceptional cut ABA – CBA -/
structure Ex (hn : 0<n) (p : Z) (e : Z×Z) (h : Nat) : Prop where
  big : 3≤h
  len : n = 6*h+3
  eq : e = (wABA (2*h),wCBA (2*h))
  add : OrbAdj hn (zw n p) (zw n e.1)
  step : odds e.1 = odds p + 1
def Step (hn : 0<n) (p : Z) (e : Z×Z) : Prop := St hn p e ∨ ∃ h, Ex hn p e h

def Run (hn : 0<n) : Z → List (Z×Z) → Z → Prop
  | s, [], u => s=u
  | s, e::l, u => Step hn s e ∧ Run hn e.2 l u

theorem Run.append : ∀ {s u v : Z} {l r : List (Z×Z)}, Run hn s l u → Run hn u r v → Run hn s (l++r) v
  | _, _, _, [], _, a, b => by cases a; exact b
  | _, _, _, _::_, _, a, b => ⟨a.1,Run.append a.2 b⟩
theorem Run.cons {s v : Z} {e : Z×Z} {l : List (Z×Z)} (a : St hn s e) (b : Run hn e.2 l v) : Run hn s (e::l) v :=
  ⟨.inl a,b⟩
theorem Run.cast {s u s' u' : Z} {l : List (Z×Z)} (a : Run hn s l u) (h : s=s') (h' : u=u') : Run hn s' l u' := by
  subst h h'; exact a
theorem run1_run {k : Nat} {f : Nat → Z} (g : Nat → Z) (h : ∀ t, t<k → St hn (g t) (lb (f t)))
    (e : ∀ t, t<k → f t = g (t+1)) : Run hn (g 0) (run1 k f) (g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run1,List.range_succ,List.map_append]
    exact (ih (fun t l => h t (by omega)) (fun t l => e t (by omega))).append
      ⟨.inl (h k (by omega)),e k (by omega)⟩
theorem run2_run {k : Nat} {f f' : Nat → Z} (g : Nat → Z) (h : ∀ t, t<k → St hn (g t) (lb (f t)))
    (h' : ∀ t, t<k → St hn (f t) (lb (f' t)))
    (e : ∀ t, t<k → f' t = g (t+1)) : Run hn (g 0) (run2 k f f') (g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run2,List.range_succ,List.flatMap_append]
    refine (ih (fun t l => h t (by omega)) (fun t l => h' t (by omega)) (fun t l => e t (by omega))).append ?_
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨.inl (h k (by omega)),.inl (h' k (by omega)),e k (by omega)⟩

theorem St.of {p x y p' y' : Z} (f : Fam hn p x y) (s : odds x = odds p+1) (a : p=p') (b : y=y') : St hn p' (lb y') := by
  subst a b
  have e := f.low
  unfold lb; rw [e]
  exact ⟨f.lo,f.hi,gray_clr f.lo.1 f.hi.1 e f.top,f.add,s,f.even,f.up,f.floor,f.roof⟩
theorem St.of2 {p x y p' x' y' : Z} (f : FamG clr2 3 hn p x y) (s : odds x = odds p+1) (a : p=p') (c : x=x') (b : y=y') :
    St hn p' (x',y') := by
  subst a b c
  exact ⟨f.lo,f.hi,gray_clr2 f.lo.1 f.hi.1 f.low f.top,f.add,s,f.even,f.up,f.floor,f.roof⟩

/-- the chain is a legal run and its last addition is legal -/
def Good (hn : 0<n) (c : Chain) : Prop :=
  ∃ u, Run hn c.src c.steps u ∧ OrbAdj hn (zw n u) (zw n c.sink) ∧ odds c.sink = odds u + 1
theorem adjc {X' Y' : Z} (h : OrbAdj hn (zw n X) (zw n Y)) (a : X=X') (b : Y=Y') : OrbAdj hn (zw n X') (zw n Y') := by
  subst a b; exact h

macro "zeq" : tactic => `(tactic| first | rfl | (
  try simp only [List.cons.injEq,and_true,true_and,sigma,xp,xm,mHi,mLo,lb]
  try omega))
macro "odd4" : tactic => `(tactic| (simp only [odds] <;> omega))
macro "st4 " t:term : tactic => `(tactic| exact St.of $t (by odd4) (by zeq) (by zeq))
macro "ad4 " t:term : tactic => `(tactic| exact adjc $t (by zeq) (by zeq))

theorem za_even {h : Nat} (a : 1≤h) : za n (2*h) = [1,2*h,1,n-4-2*h,1,1] := by
  rw [za,if_neg (by omega),if_pos (by omega)]
theorem za_odd {h : Nat} : za n (2*h+1) = [1,n-5-2*h,1,1,1,2*h+1] := by
  rw [za,if_neg (by omega),if_neg (by omega)]; zeq
theorem zg_odd {h : Nat} : zg n (2*h+1) = [1,n-3-2*h,1,2*h-1,1,1] := by
  rw [zg,if_neg (by omega),if_pos (by omega)]; zeq
theorem zg_low {h : Nat} (a : 1≤h) (b : 6*h+5≤n) : zg n (2*h) = [1,2*h,1,n-5-4*h,1,2*h+2] := by
  rw [zg,if_neg (by omega),if_neg (by omega),if_pos (by omega)]; zeq
theorem zg_mid {h : Nat} (a : 1≤h) (b : n=6*h+3) : zg n (2*h) = [1,2*h,1,2*h,1,2*h] := by
  rw [zg,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
theorem zg_hi {h : Nat} (a : 1≤h) (b : n≤6*h+1) : zg n (2*h) = [1,2*h-2,1,1,1,n-2-2*h] := by
  rw [zg,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

section
variable {mm h : Nat}
theorem good_s0 (n17 : 17≤n) (o : n=2*mm+1) : Good hn (s0 n) := by
  have hm : m n = mm := by unfold m; omega
  refine ⟨_,(run1_run (fun t => [n-3-2*t,3+2*t]) ?_ ?_).cast ?_ rfl,?_,?_⟩
  · intro t l; rw [hm] at l; st4 (f_s0 n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · rw [hm]; ad4 (a_s0 n mm hn n17 o)
  · rw [hm]; show odds (za n 0) = _; rw [show za n 0=[2,n-4,1,1] from rfl]; odd4
theorem good_s1 (n17 : 17≤n) (o : n=2*mm+1) : Good hn (s1 n) := by
  have hm : m n = mm := by unfold m; omega
  have hz : zg n 2 = [1,2,1,n-9,1,4] := zg_low (h:=1) (by omega) (by omega)
  refine ⟨_,.cons (by st4 (f_s1a n mm hn n17 o)) (.cons (by st4 (f_s1b n mm hn n17 o))
    ((run1_run (fun t => [n-9-2*t,3,1,2,1,2+2*t]) ?_ ?_).cast ?_ rfl)),?_,?_⟩
  · intro t l; rw [hm] at l; st4 (f_s1c n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · rw [hm]; show OrbAdj hn _ (zw n (zg n 2)); rw [hz]; ad4 (a_s1 n mm hn n17 o)
  · rw [hm]; show odds (zg n 2) = _; rw [hz]; odd4
theorem run_t2one (n17 : 17≤n) (o : n=2*mm+1) : Run hn (xm n 1) (t2one n) [3,1,1,n-5] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2one
  refine (run1_run (fun t => [n-4-2*t,1,1,2+2*t]) ?_ ?_).cast ?_ ?_
  · intro t l; rw [hm] at l; st4 (f_t2one n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · rw [hm]; zeq
theorem run_t2ev (n17 : 17≤n) (o : n=2*mm+1) (h1 : 1≤h) (h2 : 4*h+5≤n) :
    Run hn (xm n (2*h)) (t2ev n h) [2,n-5-2*h,1,1,1,2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2ev; rw [hm]
  refine ((run1_run (fun t => [n-3-2*h-2*t,1,2*h,2+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ ((run2_run (fun i => [2*h-2*i,n-3-4*h+2*i,1,1,2*h-1-2*i,2+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; st4 (f_t2evI n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t2evT n mm h hn n17 o h1 h2)
  · intro t l; st4 (f_t2evG n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; st4 (f_t2evA n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t2od (n17 : 17≤n) (o : n=2*mm+1) (h1 : 1≤h) (h2 : 4*h+9≤n) :
    Run hn (xm n (2*h+1)) (t2od n h) [1,2,1,n-9-2*h,1,1,1,2*h+2] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2od; rw [hm]
  refine .cons (by st4 (f_t2od0 n mm h hn n17 o h1 h2)) (((run1_run (fun t => [n-7-2*h-2*t,1,2*h+1,2,1,2+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ (.cons (by st4 (f_t2odU n mm h hn n17 o h1 h2))
      ((run2_run (fun i => [2*h-1-2*i,2,1,n-7-4*h+2*i,1,1,2*h-1-2*i,4+2*i]) ?_ ?_ ?_).cast ?_ ?_))))
  · intro t l; st4 (f_t2odI n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t2odT n mm h hn n17 o h1 h2)
  · intro t l; st4 (f_t2odG n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; st4 (f_t2odA n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t2la {q : Nat} (n17 : 17≤n) (o : n=2*mm+1) (h1 : n=4*q+11) :
    Run hn (xm n (2*q+3)) (t2la q) [1,2,1,2*q,1,1,1,2*q+4] := by
  unfold t2la
  refine .cons (by st4 (f_t2laA n mm q hn n17 o h1)) (.cons (by st4 (f_t2laB n mm q hn n17 o h1))
    ((run2_run (fun i => if i=0 then [2*q+1,2,2,1,2*q+1,4] else [2*q+1-2*i,2,1,2*i,1,1,2*q+1-2*i,4+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l
    by_cases t0 : t=0
    · subst t0; st4 (f_t2laX0 n mm q hn n17 o h1)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      simp only [if_neg t0]
      st4 (f_t2laX n mm q i hn n17 o h1 (by omega))
  · intro t l; st4 (f_t2laY n mm q t hn n17 o h1 (by omega))
  · intro t l; show _ = if t+1=0 then _ else _; rw [if_neg (by omega)]; zeq
  · rfl
  · show (if q=0 then _ else _) = _; rw [if_neg (by omega)]; zeq
theorem run_t1a (n17 : 17≤n) (o : n=2*mm+1) : Run hn (xp n 1) (t1a n) [2,2,1,1,1,n-7] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1a; rw [hm]
  refine .cons (by st4 (f_t1aA n mm hn n17 o)) (((run1_run (fun t => [n-8-2*t,1,3,4+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ (.cons (by st4 (f_t1aC n mm hn n17 o)) rfl)))
  · intro t l; st4 (f_t1aI n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t1aB n mm hn n17 o)
theorem run_t1b (n17 : 17≤n) (o : n=2*mm+1) : Run hn (xp n 2) (t1b n) [2,2,2,n-6] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1b; rw [hm]
  refine (run1_run (fun t => [n-5-2*t,2,2,1+2*t]) ?_ ?_).cast ?_ ?_
  · intro t l; st4 (f_t1b n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1c (n17 : 17≤n) (o : n=2*mm+1) : Run hn (xp n 3) (t1c n) [3,2,1,n-6] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1c; rw [hm]
  refine .cons (by st4 (f_t1cA n mm hn n17 o)) ((run1_run (fun t => [n-6-2*t,2,1,3+2*t]) ?_ ?_).cast ?_ ?_)
  · intro t l; st4 (f_t1cI n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1e (n17 : 17≤n) (o : n=2*mm+1) : Run hn (xp n 5) (t1e n) [1,4,1,1,1,1,1,n-10] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1e; rw [hm]
  refine .cons (by st4 (f_t1eA n mm hn n17 o)) (.cons (by exact St.of2 (f_t1eM n mm hn n17 o) (by odd4) (by zeq) (by zeq) (by zeq))
    (((run1_run (fun t => [n-12-2*t,2,1,1,3,1,1,3+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ (.cons (by st4 (f_t1eC n mm hn n17 o)) rfl))))
  · intro t l; st4 (f_t1eI n mm t hn n17 o (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t1eB n mm hn n17 o)
theorem run_t1od (n17 : 17≤n) (o : n=2*mm+1) (h1 : 3≤h) (h2 : 4*h+3≤n) :
    Run hn (xp n (2*h+1)) (t1od n h) [1,2,1,2*h-4,1,1,1,n-3-2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1od; rw [hm]
  refine .cons (by st4 (f_t1od0 n mm h hn n17 o h1 h2)) (((run1_run (fun t => [n-4-2*h-2*t,2,2,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
    ((run2_run (fun i => if i=0 then [2*h-3,2,2,1,2*h-3,n+1-4*h] else [2*h-3-2*i,2,1,2*i,1,1,2*h-3-2*i,n+1-4*h+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; st4 (f_t1odI n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; st4 (f_t1odX0 n mm h hn n17 o h1 h2)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      simp only [if_neg t0]
      st4 (f_t1odX n mm h i hn n17 o h1 h2 (by omega))
  · intro t l; st4 (f_t1odY n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; show _ = if t+1=0 then _ else _; rw [if_neg (by omega)]; zeq
  · show (if 0=0 then _ else _) = _; rw [if_pos rfl]; zeq
  · show (if h-2=0 then _ else _) = _; rw [if_neg (by omega)]; zeq
theorem run_t1ev (n17 : 17≤n) (o : n=2*mm+1) (h1 : 2≤h) (h2 : 6*h+5≤n) :
    Run hn (xp n (2*h)) (t1ev n h) [1,2*h-2,1,1,1,n-5-4*h,1,2*h+2] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1ev; rw [hm]
  refine .cons (by st4 (f_t1ev0 n mm h hn n17 o h1 h2)) (Run.append (u:=[2*h-3,2,1,1,2*h-3,n-5-4*h,1,6])
    (((run1_run (fun t => [n-3-2*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ ((run1_run (fun t => [2*h+1-2*t,2,1,1,2*h-3,n-5-4*h,1,2+2*t]) ?_ ?_).cast ?_ ?_)))
    ((run2_run (fun i => [2*h-3-2*i,2+2*i,1,1,2*h-3-2*i,n-5-4*h,1,6+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; st4 (f_t1evI n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t1evE n mm h hn n17 o h1 h2)
  · intro t l; st4 (f_t1evJ n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; st4 (f_t1evA0 n mm h hn n17 o h1 h2 (by omega))
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      st4 (f_t1evA n mm h i hn n17 o h1 h2 (by omega))
  · intro t l; st4 (f_t1evG n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1hi (n17 : 17≤n) (o : n=2*mm+1) (h1 : 2≤h) (h2 : n≤6*h+1) (h3 : 4*h+3≤n) :
    Run hn (xp n (2*h)) (t1hi n h) [2,2*h-2,1,1,1,n-3-2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1hi; rw [hm]
  refine .cons (by st4 (f_t1hi0 n mm h hn n17 o h1 h2 h3)) (((run1_run (fun t => [n-3-2*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
    ((run2_run (fun i => [2*h-2-2*i,2+2*i,1,1,2*h-3-2*i,n+1-4*h+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; st4 (f_t1hiI n mm h t hn n17 o h1 h2 h3 (by omega))
  · intro t l; zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; st4 (f_t1hiA0 n mm h hn n17 o h1 h2 h3 (by omega))
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      st4 (f_t1hiA n mm h i hn n17 o h1 h2 h3 (by omega))
  · intro t l; st4 (f_t1hiG n mm h t hn n17 o h1 h2 h3 (by omega))
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1sp (n17 : 17≤n) (o : n=2*mm+1) (h1 : 3≤h) (h2 : n=6*h+3) :
    Run hn (xp n (2*h)) (t1sp h) [1,2*h-4,1,3,1,2*h,1,2*h] := by
  unfold t1sp
  refine .cons (by st4 (f_t1sp0 n mm h hn n17 o h1 h2)) (Run.append (u:=[3,2*h-4,1,1,3,2*h,1,2*h-2])
    (((run1_run (fun t => [4*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ (.cons (by st4 (f_t1spJ n mm h hn n17 o h1 h2)) ?_))) ?_)
  · intro t l; st4 (f_t1spI n mm h t hn n17 o h1 h2 (by omega))
  · intro t l; zeq
  · zeq
  · st4 (f_t1spE n mm h hn n17 o h1 h2)
  · refine (run2_run (fun i => [2*h-3-2*i,2+2*i,1,1,2*h-3-2*i,2*h,1,4+2*i]) ?_ ?_ ?_).cast ?_ ?_
    · intro t l
      by_cases t0 : t=0
      · subst t0; st4 (f_t1spA0 n mm h hn n17 o h1 h2)
      · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
        st4 (f_t1spA n mm h i hn n17 o h1 h2 (by omega))
    · intro t l; st4 (f_t1spG n mm h t hn n17 o h1 h2 (by omega))
    · intro t l; zeq
    · zeq
    · zeq
  · refine .cons ?_ ⟨.inr ⟨h,h1,h2,rfl,?_,?_⟩,.inl ?_,rfl⟩
    · by_cases t0 : h=3
      · subst t0; st4 (f_t1spA0 n mm 3 hn n17 o h1 h2)
      · st4 (f_t1spA n mm h (h-4) hn n17 o h1 h2 (by omega))
    · exact a_spA n mm h hn n17 o h1 h2
    · simp only [wABA,lb,odds]; omega
    · exact St.of (f_t1spR n mm h hn n17 o h1 h2) (by odd4) rfl rfl

theorem good_t2 {c : Nat} (n17 : 17≤n) (o : n=2*mm+1) (c1 : 1≤c) (c2 : c≤mm-2) : Good hn (t2 n c) := by
  have hm : m n = mm := by unfold m; omega
  by_cases e1 : c=1
  · subst e1
    refine ⟨_,run_t2one n17 o,?_,?_⟩
    · ad4 (a_t2one n mm hn n17 o)
    · show odds (za n 1) = _; rw [show za n 1=[1,n-5,1,1,1,1] from rfl]; odd4
  have hs : (t2 n c).sink = za n (c+1) := by simp [t2,e1]
  unfold Good
  rw [hs]
  by_cases ev : c%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, c=2*h := ⟨c/2,by omega⟩
    have hl : (t2 n (2*h)).steps = t2ev n h := by
      simp only [t2]; rw [if_neg e1,if_pos ev,show 2*h/2=h by omega]
    rw [hl,za_odd]
    exact ⟨_,run_t2ev n17 o (by omega) (by omega),by ad4 (a_t2ev n mm h hn n17 o (by omega) (by omega)),by odd4⟩
  obtain ⟨h,rfl⟩ : ∃ h, c=2*h+1 := ⟨c/2,by omega⟩
  rw [show 2*h+1+1=2*(h+1) by omega,za_even (by omega)]
  by_cases la : 2*h+1=mm-2
  · obtain ⟨q,rfl⟩ : ∃ q, h=q+1 := ⟨h-1,by omega⟩
    have hl : (t2 n (2*(q+1)+1)).steps = t2la q := by
      simp only [t2]; rw [if_neg e1,if_neg ev,hm,if_pos la,show (n-11)/4=q by omega]
    rw [hl]
    refine ⟨_,run_t2la n17 o (by omega),?_,by odd4⟩
    ad4 (a_t2la n mm q hn n17 o (by omega))
  · have hl : (t2 n (2*h+1)).steps = t2od n h := by
      simp only [t2]; rw [if_neg e1,if_neg ev,hm,if_neg la,show (2*h+1)/2=h by omega]
    rw [hl]
    exact ⟨_,run_t2od n17 o (by omega) (by omega),by ad4 (a_t2od n mm h hn n17 o (by omega) (by omega)),by odd4⟩

theorem good_t1 {c : Nat} (n17 : 17≤n) (o : n=2*mm+1) (c1 : 1≤c) (c2 : c≤mm-1) : Good hn (t1 n c) := by
  by_cases e1 : c=1
  · subst e1
    have hz : zg n 5 = [1,n-7,1,3,1,1] := zg_odd (h:=2)
    refine ⟨_,run_t1a n17 o,?_,?_⟩
    · show OrbAdj hn _ (zw n (zg n 5)); rw [hz]; exact a_t1a n mm hn n17 o
    · show odds (zg n 5) = _; rw [hz]; odd4
  by_cases e2 : c=2
  · subst e2
    refine ⟨_,run_t1b n17 o,a_t1b n mm hn n17 o,?_⟩
    show odds (zg n 0) = _; rw [show zg n 0=[2,n-5,1,2] from rfl]; odd4
  by_cases e3 : c=3
  · subst e3
    have hz : za n 2 = [1,2,1,n-6,1,1] := za_even (h:=1) (by omega)
    refine ⟨_,run_t1c n17 o,?_,?_⟩
    · show OrbAdj hn _ (zw n (za n 2)); rw [hz]; exact a_t1c n mm hn n17 o
    · show odds (za n 2) = _; rw [hz]; odd4
  by_cases e5 : c=5
  · subst e5
    have hz : zg n 3 = [1,n-5,1,1,1,1] := zg_odd (h:=1)
    refine ⟨_,run_t1e n17 o,?_,?_⟩
    · show OrbAdj hn _ (zw n (zg n 3)); rw [hz]; exact a_t1e n mm hn n17 o
    · show odds (zg n 3) = _; rw [hz]; odd4
  have hs : (t1 n c).sink = zg n c := by simp [t1,e1,e2,e3,e5]
  unfold Good
  rw [hs]
  by_cases od : c%2=1
  · obtain ⟨h,rfl⟩ : ∃ h, c=2*h+1 := ⟨c/2,by omega⟩
    have hl : (t1 n (2*h+1)).steps = t1od n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_pos od,show (2*h+1)/2=h by omega]
    rw [hl,zg_odd]
    exact ⟨_,run_t1od n17 o (by omega) (by omega),by ad4 (a_t1od n mm h hn n17 o (by omega) (by omega)),by odd4⟩
  obtain ⟨h,rfl⟩ : ∃ h, c=2*h := ⟨c/2,by omega⟩
  by_cases lo : 3*(2*h)+5≤n
  · have hl : (t1 n (2*h)).steps = t1ev n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_pos lo,show 2*h/2=h by omega]
    rw [hl,zg_low (by omega) (by omega)]
    exact ⟨_,run_t1ev n17 o (by omega) (by omega),by ad4 (a_t1ev n mm h hn n17 o (by omega) (by omega)),by odd4⟩
  by_cases md : 3*(2*h)+3=n
  · have hl : (t1 n (2*h)).steps = t1sp h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_neg lo,if_pos md,show 2*h/2=h by omega]
    rw [hl,zg_mid (by omega) (by omega)]
    exact ⟨_,run_t1sp n17 o (by omega) (by omega),a_spZ n mm h hn n17 o (by omega) (by omega),by odd4⟩
  · have hl : (t1 n (2*h)).steps = t1hi n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_neg lo,if_neg md,show 2*h/2=h by omega]
    rw [hl,zg_hi (by omega) (by omega)]
    exact ⟨_,run_t1hi n17 o (by omega) (by omega) (by omega),by ad4 (a_t1hi n mm h hn n17 o (by omega) (by omega) (by omega)),by odd4⟩

/-- **Every chain is a legal alternating run.** -/
theorem good_all (n17 : 17≤n) (o : n=2*mm+1) : ∀ c ∈ chains n, Good hn c := by
  have hm : m n = mm := by unfold m; omega
  intro c hc
  unfold chains at hc
  rw [hm] at hc
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hc
  rcases hc with rfl|rfl|⟨i,l,rfl⟩|⟨i,l,rfl⟩
  · exact good_s0 n17 o
  · exact good_s1 n17 o
  · exact good_t2 n17 o (by omega) (by omega)
  · exact good_t1 n17 o (by omega) (by omega)
end

theorem Run.step : ∀ {s u : Z} {l : List (Z×Z)}, Run hn s l u → ∀ e∈l, ∃ p, Step hn p e
  | _, _, [], _, e, h => by simp at h
  | s, _, a::l, r, e, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨s,r.1⟩
    · exact Run.step r.2 e h
/-- the last word is the source or an odd end of a cut -/
theorem Run.last : ∀ {s u : Z} {l : List (Z×Z)}, Run hn s l u → u = s ∨ ∃ e∈l, e.2=u
  | _, _, [], r => .inl r.symm
  | s, _, a::l, r => by
    rcases Run.last r.2 with rfl|⟨e,m,h⟩
    · exact .inr ⟨a,by simp,rfl⟩
    · exact .inr ⟨e,by simp [m],h⟩
/-- additions of a run: legal, from the source or an odd cut end, to an even cut end or the sink -/
theorem Run.adds : ∀ {s t u : Z} {l : List (Z×Z)}, Run hn s l u → OrbAdj hn (zw n u) (zw n t) →
    ∀ e∈Board4.adds s t l, OrbAdj hn (zw n e.1) (zw n e.2) ∧ (e.1=t ∨ ∃ d∈l, d.1=e.1) ∧ (e.2=s ∨ ∃ d∈l, d.2=e.2)
  | s, t, _, [], r, a, e, h => by
    cases r
    simp only [Board4.adds,List.mem_cons,List.not_mem_nil,or_false] at h
    subst h; exact ⟨OrbAdj.symm _ _ a,.inl rfl,.inl rfl⟩
  | s, t, _, b::l, r, a, e, h => by
    rw [Board4.adds,List.mem_cons] at h
    rcases h with rfl|h
    · refine ⟨OrbAdj.symm _ _ ?_,.inr ⟨b,by simp,rfl⟩,.inl rfl⟩
      rcases r.1 with q|⟨_,q⟩
      · exact q.add
      · exact q.add
    · obtain ⟨x,y,z⟩ := Run.adds r.2 a e h
      refine ⟨x,y.imp id (fun ⟨d,m,q⟩ => ⟨d,by simp [m],q⟩),.inr ?_⟩
      rcases z with z|⟨d,m,q⟩
      · exact ⟨b,by simp,z.symm⟩
      · exact ⟨d,by simp [m],q⟩
end Board4

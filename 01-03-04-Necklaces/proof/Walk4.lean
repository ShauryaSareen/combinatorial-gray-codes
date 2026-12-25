import Ord0
import Ord1
import Ord2
import Ord3
/-! GENERATED from Chains4 by gen/walk5.py. The runs of Chains4 again, now recording for each step its family
(`Cu`), the chain it belongs to, and that the last addition goes forward. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4.W
variable {n : Nat} {hn : 0<n} {X Y : Z} {K : Nat×Nat}

structure CSt (hn : 0<n) (K : Nat×Nat) (p : Z) (e : Z×Z) : Prop where
  st : St hn p e
  cu : Cu n K p e.1 e.2
def Step (hn : 0<n) (K : Nat×Nat) (p : Z) (e : Z×Z) : Prop :=
  CSt hn K p e ∨ ∃ h, K = (1,2*h) ∧ Ex hn p e h ∧ p = [3,2*h,1,2*h-2,1,1,1,2*h-2]
def Run (hn : 0<n) (K : Nat×Nat) : Z → List (Z×Z) → Z → Prop
  | s, [], u => s=u
  | s, e::l, u => Step hn K s e ∧ Run hn K e.2 l u
def Good (hn : 0<n) (K : Nat×Nat) (c : Chain) : Prop :=
  ∃ u, Run hn K c.src c.steps u ∧ OrbAdj hn (zw n u) (zw n c.sink) ∧ odds c.sink = odds u + 1 ∧
    (better true 0 u c.sink ∨ ∃ h, 3≤h ∧ n=6*h+3 ∧ K=(1,2*h) ∧ u=[1,2*h-4,1,3,1,2*h,1,2*h])
theorem CSt.of {p x y p' y' : Z} (f : Fam hn p x y) (c : Cu n K p x y) (s : odds x = odds p+1) (a : p=p') (b : y=y') :
    CSt hn K p' (lb y') := by
  subst a b
  have e := f.low
  exact ⟨St.of f s rfl rfl,by unfold lb; rw [e]; exact c⟩
theorem CSt.of2 {p x y p' x' y' : Z} (f : FamG clr2 3 hn p x y) (d : Cu n K p x y) (s : odds x = odds p+1) (a : p=p') (c : x=x') (b : y=y') :
    CSt hn K p' (x',y') := by
  subst a b c
  exact ⟨St.of2 f s rfl rfl rfl,d⟩
theorem fwc {X' Y' : Z} (h : better true 0 X Y) (a : X=X') (b : Y=Y') : better true 0 X' Y' := by
  subst a b; exact h
local macro "ct4 " t:term:max c:term:max : tactic => `(tactic| exact CSt.of $t $c (by odd4) (by zeq) (by zeq))
local macro "fe4 " t:term : tactic => `(tactic| exact fwc $t (by zeq) (by zeq))
theorem Run.append : ∀ {s u v : Z} {l r : List (Z×Z)}, Run hn K s l u → Run hn K u r v → Run hn K s (l++r) v
  | _, _, _, [], _, a, b => by cases a; exact b
  | _, _, _, _::_, _, a, b => ⟨a.1,Run.append a.2 b⟩
theorem Run.cons {s v : Z} {e : Z×Z} {l : List (Z×Z)} (a : CSt hn K s e) (b : Run hn K e.2 l v) : Run hn K s (e::l) v :=
  ⟨.inl a,b⟩
theorem Run.cast {s u s' u' : Z} {l : List (Z×Z)} (a : Run hn K s l u) (h : s=s') (h' : u=u') : Run hn K s' l u' := by
  subst h h'; exact a
theorem run1_run {k : Nat} {f : Nat → Z} (g : Nat → Z) (h : ∀ t, t<k → CSt hn K (g t) (lb (f t)))
    (e : ∀ t, t<k → f t = g (t+1)) : Run hn K (g 0) (run1 k f) (g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run1,List.range_succ,List.map_append]
    exact (ih (fun t l => h t (by omega)) (fun t l => e t (by omega))).append
      ⟨.inl (h k (by omega)),e k (by omega)⟩
theorem run2_run {k : Nat} {f f' : Nat → Z} (g : Nat → Z) (h : ∀ t, t<k → CSt hn K (g t) (lb (f t)))
    (h' : ∀ t, t<k → CSt hn K (f t) (lb (f' t)))
    (e : ∀ t, t<k → f' t = g (t+1)) : Run hn K (g 0) (run2 k f f') (g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run2,List.range_succ,List.flatMap_append]
    refine (ih (fun t l => h t (by omega)) (fun t l => h' t (by omega)) (fun t l => e t (by omega))).append ?_
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨.inl (h k (by omega)),.inl (h' k (by omega)),e k (by omega)⟩


section
variable {mm h : Nat}
theorem good_s0 (n17 : 17≤n) (o : n=2*mm+1) : Good hn (0,0) (s0 n) := by
  have hm : m n = mm := by unfold m; omega
  refine ⟨_,(W.run1_run (fun t => [n-3-2*t,3+2*t]) ?_ ?_).cast ?_ rfl,?_,?_,?_⟩
  · intro t l; rw [hm] at l; ct4 (f_s0 n mm t hn n17 o (by omega)) (Cu.s0 t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · rw [hm]; ad4 (a_s0 n mm hn n17 o)
  · rw [hm]; show odds (za n 0) = _; rw [show za n 0=[2,n-4,1,1] from rfl]; odd4
  · rw [hm]; exact .inl (by show better true 0 _ (za n 0); rw [show za n 0=[2,n-4,1,1] from rfl]; fe4 (fw_s0_end n mm n17 o))
theorem good_s1 (n17 : 17≤n) (o : n=2*mm+1) : Good hn (0,1) (s1 n) := by
  have hm : m n = mm := by unfold m; omega
  have hz : zg n 2 = [1,2,1,n-9,1,4] := zg_low (h:=1) (by omega) (by omega)
  refine ⟨_,.cons (by ct4 (f_s1a n mm hn n17 o) (Cu.s1a  rfl rfl rfl rfl)) (.cons (by ct4 (f_s1b n mm hn n17 o) (Cu.s1b  rfl rfl rfl rfl))
    ((W.run1_run (fun t => [n-9-2*t,3,1,2,1,2+2*t]) ?_ ?_).cast ?_ rfl)),?_,?_,?_⟩
  · intro t l; rw [hm] at l; ct4 (f_s1c n mm t hn n17 o (by omega)) (Cu.s1c t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · rw [hm]; show OrbAdj hn _ (zw n (zg n 2)); rw [hz]; ad4 (a_s1 n mm hn n17 o)
  · rw [hm]; show odds (zg n 2) = _; rw [hz]; odd4
  · rw [hm]; exact .inl (by show better true 0 _ (zg n 2); rw [hz]; fe4 (fw_s1_end n mm n17 o))
theorem run_t2one (n17 : 17≤n) (o : n=2*mm+1) : Run hn (2,1) (xm n 1) (t2one n) [3,1,1,n-5] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2one
  refine (W.run1_run (fun t => [n-4-2*t,1,1,2+2*t]) ?_ ?_).cast ?_ ?_
  · intro t l; rw [hm] at l; ct4 (f_t2one n mm t hn n17 o (by omega)) (Cu.t2one t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · rw [hm]; zeq
theorem run_t2ev (n17 : 17≤n) (o : n=2*mm+1) (h1 : 1≤h) (h2 : 4*h+5≤n) :
    Run hn (2,2*h) (xm n (2*h)) (t2ev n h) [2,n-5-2*h,1,1,1,2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2ev; rw [hm]
  refine ((W.run1_run (fun t => [n-3-2*h-2*t,1,2*h,2+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ ((W.run2_run (fun i => [2*h-2*i,n-3-4*h+2*i,1,1,2*h-1-2*i,2+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; ct4 (f_t2evI n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2evI h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t2evT n mm h hn n17 o h1 h2) (Cu.t2evT h h1 h2 rfl rfl rfl rfl)
  · intro t l; ct4 (f_t2evG n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2evG h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t2evA n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2evA h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t2od (n17 : 17≤n) (o : n=2*mm+1) (h1 : 1≤h) (h2 : 4*h+9≤n) :
    Run hn (2,2*h+1) (xm n (2*h+1)) (t2od n h) [1,2,1,n-9-2*h,1,1,1,2*h+2] := by
  have hm : m n = mm := by unfold m; omega
  unfold t2od; rw [hm]
  refine .cons (by ct4 (f_t2od0 n mm h hn n17 o h1 h2) (Cu.t2od0 h h1 h2 rfl rfl rfl rfl)) (((W.run1_run (fun t => [n-7-2*h-2*t,1,2*h+1,2,1,2+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ (.cons (by ct4 (f_t2odU n mm h hn n17 o h1 h2) (Cu.t2odU h h1 h2 rfl rfl rfl rfl))
      ((W.run2_run (fun i => [2*h-1-2*i,2,1,n-7-4*h+2*i,1,1,2*h-1-2*i,4+2*i]) ?_ ?_ ?_).cast ?_ ?_))))
  · intro t l; ct4 (f_t2odI n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2odI h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t2odT n mm h hn n17 o h1 h2) (Cu.t2odT h h1 h2 rfl rfl rfl rfl)
  · intro t l; ct4 (f_t2odG n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2odG h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t2odA n mm h t hn n17 o h1 h2 (by omega)) (Cu.t2odA h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t2la {q : Nat} (n17 : 17≤n) (o : n=2*mm+1) (h1 : n=4*q+11) :
    Run hn (2,2*q+3) (xm n (2*q+3)) (t2la q) [1,2,1,2*q,1,1,1,2*q+4] := by
  unfold t2la
  refine .cons (by ct4 (f_t2laA n mm q hn n17 o h1) (Cu.t2laA q h1 rfl rfl rfl rfl)) (.cons (by ct4 (f_t2laB n mm q hn n17 o h1) (Cu.t2laB q h1 rfl rfl rfl rfl))
    ((W.run2_run (fun i => if i=0 then [2*q+1,2,2,1,2*q+1,4] else [2*q+1-2*i,2,1,2*i,1,1,2*q+1-2*i,4+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l
    by_cases t0 : t=0
    · subst t0; ct4 (f_t2laX0 n mm q hn n17 o h1) (Cu.t2laX0 q h1 rfl rfl rfl rfl)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      simp only [if_neg t0]
      ct4 (f_t2laX n mm q i hn n17 o h1 (by omega)) (Cu.t2laX q i h1 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t2laY n mm q t hn n17 o h1 (by omega)) (Cu.t2laY q t h1 (by omega) rfl rfl rfl rfl)
  · intro t l; show _ = if t+1=0 then _ else _; rw [if_neg (by omega)]; zeq
  · rfl
  · show (if q=0 then _ else _) = _; rw [if_neg (by omega)]; zeq
theorem run_t1a (n17 : 17≤n) (o : n=2*mm+1) : Run hn (1,1) (xp n 1) (t1a n) [2,2,1,1,1,n-7] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1a; rw [hm]
  refine .cons (by ct4 (f_t1aA n mm hn n17 o) (Cu.t1aA  rfl rfl rfl rfl)) (((W.run1_run (fun t => [n-8-2*t,1,3,4+2*t]) ?_ ?_).cast ?_ rfl).append
    (.cons ?_ (.cons (by ct4 (f_t1aC n mm hn n17 o) (Cu.t1aC  rfl rfl rfl rfl)) rfl)))
  · intro t l; ct4 (f_t1aI n mm t hn n17 o (by omega)) (Cu.t1aI t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t1aB n mm hn n17 o) (Cu.t1aB  rfl rfl rfl rfl)
theorem run_t1b (n17 : 17≤n) (o : n=2*mm+1) : Run hn (1,2) (xp n 2) (t1b n) [2,2,2,n-6] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1b; rw [hm]
  refine (W.run1_run (fun t => [n-5-2*t,2,2,1+2*t]) ?_ ?_).cast ?_ ?_
  · intro t l; ct4 (f_t1b n mm t hn n17 o (by omega)) (Cu.t1b t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1c (n17 : 17≤n) (o : n=2*mm+1) : Run hn (1,3) (xp n 3) (t1c n) [3,2,1,n-6] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1c; rw [hm]
  refine .cons (by ct4 (f_t1cA n mm hn n17 o) (Cu.t1cA  rfl rfl rfl rfl)) ((W.run1_run (fun t => [n-6-2*t,2,1,3+2*t]) ?_ ?_).cast ?_ ?_)
  · intro t l; ct4 (f_t1cI n mm t hn n17 o (by omega)) (Cu.t1cI t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1e (n17 : 17≤n) (o : n=2*mm+1) : Run hn (1,5) (xp n 5) (t1e n) [1,4,1,1,1,1,1,n-10] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1e; rw [hm]
  refine .cons (by ct4 (f_t1eA n mm hn n17 o) (Cu.t1eA  rfl rfl rfl rfl)) (.cons (by exact CSt.of2 (f_t1eM n mm hn n17 o) (Cu.t1eM rfl rfl rfl rfl) (by odd4) (by zeq) (by zeq) (by zeq))
    (((W.run1_run (fun t => [n-12-2*t,2,1,1,3,1,1,3+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ (.cons (by ct4 (f_t1eC n mm hn n17 o) (Cu.t1eC  rfl rfl rfl rfl)) rfl))))
  · intro t l; ct4 (f_t1eI n mm t hn n17 o (by omega)) (Cu.t1eI t (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t1eB n mm hn n17 o) (Cu.t1eB  rfl rfl rfl rfl)
theorem run_t1od (n17 : 17≤n) (o : n=2*mm+1) (h1 : 3≤h) (h2 : 4*h+5≤n) :
    Run hn (1,2*h+1) (xp n (2*h+1)) (t1od n h) [1,2,1,2*h-4,1,1,1,n-3-2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1od; rw [hm]
  refine .cons (by ct4 (f_t1od0 n mm h hn n17 o h1 (by omega)) (Cu.t1od0 h h1 h2 rfl rfl rfl rfl)) (((W.run1_run (fun t => [n-4-2*h-2*t,2,2,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
    ((W.run2_run (fun i => if i=0 then [2*h-3,2,2,1,2*h-3,n+1-4*h] else [2*h-3-2*i,2,1,2*i,1,1,2*h-3-2*i,n+1-4*h+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; ct4 (f_t1odI n mm h t hn n17 o h1 (by omega) (by omega)) (Cu.t1odI h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; ct4 (f_t1odX0 n mm h hn n17 o h1 (by omega)) (Cu.t1odX0 h h1 h2 rfl rfl rfl rfl)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      simp only [if_neg t0]
      ct4 (f_t1odX n mm h i hn n17 o h1 (by omega) (by omega)) (Cu.t1odX h i h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t1odY n mm h t hn n17 o h1 (by omega) (by omega)) (Cu.t1odY h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; show _ = if t+1=0 then _ else _; rw [if_neg (by omega)]; zeq
  · show (if 0=0 then _ else _) = _; rw [if_pos rfl]; zeq
  · show (if h-2=0 then _ else _) = _; rw [if_neg (by omega)]; zeq
theorem run_t1ev (n17 : 17≤n) (o : n=2*mm+1) (h1 : 2≤h) (h2 : 6*h+5≤n) :
    Run hn (1,2*h) (xp n (2*h)) (t1ev n h) [1,2*h-2,1,1,1,n-5-4*h,1,2*h+2] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1ev; rw [hm]
  refine .cons (by ct4 (f_t1ev0 n mm h hn n17 o h1 h2) (Cu.t1ev0 h h1 h2 rfl rfl rfl rfl)) (Run.append (u:=[2*h-3,2,1,1,2*h-3,n-5-4*h,1,6])
    (((W.run1_run (fun t => [n-3-2*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ ((W.run1_run (fun t => [2*h+1-2*t,2,1,1,2*h-3,n-5-4*h,1,2+2*t]) ?_ ?_).cast ?_ ?_)))
    ((W.run2_run (fun i => [2*h-3-2*i,2+2*i,1,1,2*h-3-2*i,n-5-4*h,1,6+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; ct4 (f_t1evI n mm h t hn n17 o h1 h2 (by omega)) (Cu.t1evI h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t1evE n mm h hn n17 o h1 h2) (Cu.t1evE h h1 h2 rfl rfl rfl rfl)
  · intro t l; ct4 (f_t1evJ n mm h t hn n17 o h1 h2 (by omega)) (Cu.t1evJ h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; ct4 (f_t1evA0 n mm h hn n17 o h1 h2 (by omega)) (Cu.t1evA0 h h1 h2 (by omega) rfl rfl rfl rfl)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      ct4 (f_t1evA n mm h i hn n17 o h1 h2 (by omega)) (Cu.t1evA h i h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t1evG n mm h t hn n17 o h1 h2 (by omega)) (Cu.t1evG h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1hi (n17 : 17≤n) (o : n=2*mm+1) (h1 : 2≤h) (h2 : n≤6*h+1) (h3 : 4*h+3≤n) :
    Run hn (1,2*h) (xp n (2*h)) (t1hi n h) [2,2*h-2,1,1,1,n-3-2*h] := by
  have hm : m n = mm := by unfold m; omega
  unfold t1hi; rw [hm]
  refine .cons (by ct4 (f_t1hi0 n mm h hn n17 o h1 h2 h3) (Cu.t1hi0 h h1 h2 h3 rfl rfl rfl rfl)) (((W.run1_run (fun t => [n-3-2*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
    ((W.run2_run (fun i => [2*h-2-2*i,2+2*i,1,1,2*h-3-2*i,n+1-4*h+2*i]) ?_ ?_ ?_).cast ?_ ?_))
  · intro t l; ct4 (f_t1hiI n mm h t hn n17 o h1 h2 h3 (by omega)) (Cu.t1hiI h t h1 h2 h3 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · intro t l
    by_cases t0 : t=0
    · subst t0; ct4 (f_t1hiA0 n mm h hn n17 o h1 h2 h3 (by omega)) (Cu.t1hiA0 h h1 h2 h3 (by omega) rfl rfl rfl rfl)
    · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
      ct4 (f_t1hiA n mm h i hn n17 o h1 h2 h3 (by omega)) (Cu.t1hiA h i h1 h2 h3 (by omega) rfl rfl rfl rfl)
  · intro t l; ct4 (f_t1hiG n mm h t hn n17 o h1 h2 h3 (by omega)) (Cu.t1hiG h t h1 h2 h3 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · zeq
theorem run_t1sp (n17 : 17≤n) (o : n=2*mm+1) (h1 : 3≤h) (h2 : n=6*h+3) :
    Run hn (1,2*h) (xp n (2*h)) (t1sp h) [1,2*h-4,1,3,1,2*h,1,2*h] := by
  unfold t1sp
  refine .cons (by ct4 (f_t1sp0 n mm h hn n17 o h1 h2) (Cu.t1sp0 h h1 h2 rfl rfl rfl rfl)) (Run.append (u:=[3,2*h-4,1,1,3,2*h,1,2*h-2])
    (((W.run1_run (fun t => [4*h-2*t,2,1,1,2*h-3,2+2*t]) ?_ ?_).cast ?_ rfl).append
      (.cons ?_ (.cons (by ct4 (f_t1spJ n mm h hn n17 o h1 h2) (Cu.t1spJ h h1 h2 rfl rfl rfl rfl)) ?_))) ?_)
  · intro t l; ct4 (f_t1spI n mm h t hn n17 o h1 h2 (by omega)) (Cu.t1spI h t h1 h2 (by omega) rfl rfl rfl rfl)
  · intro t l; zeq
  · zeq
  · ct4 (f_t1spE n mm h hn n17 o h1 h2) (Cu.t1spE h h1 h2 rfl rfl rfl rfl)
  · refine (W.run2_run (fun i => [2*h-3-2*i,2+2*i,1,1,2*h-3-2*i,2*h,1,4+2*i]) ?_ ?_ ?_).cast ?_ ?_
    · intro t l
      by_cases t0 : t=0
      · subst t0; ct4 (f_t1spA0 n mm h hn n17 o h1 h2) (Cu.t1spA0 h h1 h2 rfl rfl rfl rfl)
      · obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
        ct4 (f_t1spA n mm h i hn n17 o h1 h2 (by omega)) (Cu.t1spA h i h1 h2 (by omega) rfl rfl rfl rfl)
    · intro t l; ct4 (f_t1spG n mm h t hn n17 o h1 h2 (by omega)) (Cu.t1spG h t h1 h2 (by omega) rfl rfl rfl rfl)
    · intro t l; zeq
    · zeq
    · zeq
  · refine .cons ?_ ⟨.inr ⟨h,rfl,⟨h1,h2,rfl,?_,?_⟩,?_⟩,.inl ?_,rfl⟩
    · by_cases t0 : h=3
      · subst t0; ct4 (f_t1spA0 n mm 3 hn n17 o h1 h2) (Cu.t1spA0 3 h1 h2 rfl rfl rfl rfl)
      · ct4 (f_t1spA n mm h (h-4) hn n17 o h1 h2 (by omega)) (Cu.t1spA h (h-4) h1 h2 (by omega) rfl rfl rfl rfl)
    · exact a_spA n mm h hn n17 o h1 h2
    · simp only [wABA,lb,odds]; omega
    · rfl
    · exact CSt.of (f_t1spR n mm h hn n17 o h1 h2) (Cu.t1spR h h1 h2 rfl rfl rfl rfl) (by odd4) rfl rfl

theorem good_t2 {c : Nat} (n17 : 17≤n) (o : n=2*mm+1) (c1 : 1≤c) (c2 : c≤mm-2) : Good hn (2,c) (t2 n c) := by
  have hm : m n = mm := by unfold m; omega
  by_cases e1 : c=1
  · subst e1
    refine ⟨_,run_t2one n17 o,?_,?_,.inl (by fe4 (fw_t2one_end n mm n17 o))⟩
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
    exact ⟨_,run_t2ev n17 o (by omega) (by omega),by ad4 (a_t2ev n mm h hn n17 o (by omega) (by omega)),by odd4,.inl (by fe4 (fw_t2ev_end n mm h n17 o (by omega) (by omega)))⟩
  obtain ⟨h,rfl⟩ : ∃ h, c=2*h+1 := ⟨c/2,by omega⟩
  rw [show 2*h+1+1=2*(h+1) by omega,za_even (by omega)]
  by_cases la : 2*h+1=mm-2
  · obtain ⟨q,rfl⟩ : ∃ q, h=q+1 := ⟨h-1,by omega⟩
    have hl : (t2 n (2*(q+1)+1)).steps = t2la q := by
      simp only [t2]; rw [if_neg e1,if_neg ev,hm,if_pos la,show (n-11)/4=q by omega]
    rw [hl]
    refine ⟨_,run_t2la n17 o (by omega),?_,by odd4,.inl (by fe4 (fw_t2la_end n mm q n17 o (by omega)))⟩
    ad4 (a_t2la n mm q hn n17 o (by omega))
  · have hl : (t2 n (2*h+1)).steps = t2od n h := by
      simp only [t2]; rw [if_neg e1,if_neg ev,hm,if_neg la,show (2*h+1)/2=h by omega]
    rw [hl]
    exact ⟨_,run_t2od n17 o (by omega) (by omega),by ad4 (a_t2od n mm h hn n17 o (by omega) (by omega)),by odd4,.inl (by fe4 (fw_t2od_end n mm h n17 o (by omega) (by omega)))⟩

theorem good_t1 {c : Nat} (n17 : 17≤n) (o : n=2*mm+1) (c1 : 1≤c) (c2 : c≤mm-1) : Good hn (1,c) (t1 n c) := by
  by_cases e1 : c=1
  · subst e1
    have hz : zg n 5 = [1,n-7,1,3,1,1] := zg_odd (h:=2)
    refine ⟨_,run_t1a n17 o,?_,?_,.inl ?_⟩
    · show OrbAdj hn _ (zw n (zg n 5)); rw [hz]; exact a_t1a n mm hn n17 o
    · show odds (zg n 5) = _; rw [hz]; odd4
    · show better true 0 _ (zg n 5); rw [hz]; fe4 (fw_t1a_end n mm n17 o)
  by_cases e2 : c=2
  · subst e2
    refine ⟨_,run_t1b n17 o,a_t1b n mm hn n17 o,?_,.inl (by fe4 (fw_t1b_end n mm n17 o))⟩
    show odds (zg n 0) = _; rw [show zg n 0=[2,n-5,1,2] from rfl]; odd4
  by_cases e3 : c=3
  · subst e3
    have hz : za n 2 = [1,2,1,n-6,1,1] := za_even (h:=1) (by omega)
    refine ⟨_,run_t1c n17 o,?_,?_,.inl ?_⟩
    · show OrbAdj hn _ (zw n (za n 2)); rw [hz]; exact a_t1c n mm hn n17 o
    · show odds (za n 2) = _; rw [hz]; odd4
    · show better true 0 _ (za n 2); rw [hz]; fe4 (fw_t1c_end n mm n17 o)
  by_cases e5 : c=5
  · subst e5
    have hz : zg n 3 = [1,n-5,1,1,1,1] := zg_odd (h:=1)
    refine ⟨_,run_t1e n17 o,?_,?_,.inl ?_⟩
    · show OrbAdj hn _ (zw n (zg n 3)); rw [hz]; exact a_t1e n mm hn n17 o
    · show odds (zg n 3) = _; rw [hz]; odd4
    · show better true 0 _ (zg n 3); rw [hz]; fe4 (fw_t1e_end n mm n17 o)
  have hs : (t1 n c).sink = zg n c := by simp [t1,e1,e2,e3,e5]
  unfold Good
  rw [hs]
  by_cases od : c%2=1
  · obtain ⟨h,rfl⟩ : ∃ h, c=2*h+1 := ⟨c/2,by omega⟩
    have hl : (t1 n (2*h+1)).steps = t1od n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_pos od,show (2*h+1)/2=h by omega]
    rw [hl,zg_odd]
    exact ⟨_,run_t1od n17 o (by omega) (by omega),by ad4 (a_t1od n mm h hn n17 o (by omega) (by omega)),by odd4,.inl (by fe4 (fw_t1od_end n mm h n17 o (by omega) (by omega)))⟩
  obtain ⟨h,rfl⟩ : ∃ h, c=2*h := ⟨c/2,by omega⟩
  by_cases lo : 3*(2*h)+5≤n
  · have hl : (t1 n (2*h)).steps = t1ev n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_pos lo,show 2*h/2=h by omega]
    rw [hl,zg_low (by omega) (by omega)]
    exact ⟨_,run_t1ev n17 o (by omega) (by omega),by ad4 (a_t1ev n mm h hn n17 o (by omega) (by omega)),by odd4,.inl (by fe4 (fw_t1ev_end n mm h n17 o (by omega) (by omega)))⟩
  by_cases md : 3*(2*h)+3=n
  · have hl : (t1 n (2*h)).steps = t1sp h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_neg lo,if_pos md,show 2*h/2=h by omega]
    rw [hl,zg_mid (by omega) (by omega)]
    exact ⟨_,run_t1sp n17 o (by omega) (by omega),a_spZ n mm h hn n17 o (by omega) (by omega),by odd4,.inr ⟨h,by omega,by omega,rfl,rfl⟩⟩
  · have hl : (t1 n (2*h)).steps = t1hi n h := by
      simp only [t1]; rw [if_neg e1,if_neg e2,if_neg e3,if_neg e5,if_neg od,if_neg lo,if_neg md,show 2*h/2=h by omega]
    rw [hl,zg_hi (by omega) (by omega)]
    exact ⟨_,run_t1hi n17 o (by omega) (by omega) (by omega),by ad4 (a_t1hi n mm h hn n17 o (by omega) (by omega) (by omega)),by odd4,.inl (by fe4 (fw_t1hi_end n mm h n17 o (by omega) (by omega) (by omega)))⟩

end
end Board4.W

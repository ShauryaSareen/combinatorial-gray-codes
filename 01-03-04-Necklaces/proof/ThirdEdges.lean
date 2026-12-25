import FinePivot
import Facts4
/-! F1-05. No end of an added edge or of a switch edge of the r = 3 board is a spaced word: each of them
contains two adjacent ones. Hence all these edges are `FineAdj` edges. -/
open DD Flux
namespace Board4
variable {n : Nat} {hn : 0<n}

/-- some ones-run has length at least two -/
def Two : Z → Prop
  | _::o::s => 2≤o ∨ Two s
  | _ => False

theorem Two.spell : ∀ {X : Z}, Two X → ∃ i, (spell X)[i]?=some true ∧ (spell X)[i+1]?=some true
  | [], h => h.elim
  | [_], h => h.elim
  | z::o::s, h => by
    rcases h with h|h
    · have t : ∀ e, e<2 → (Board4.spell (z::o::s))[z+e]?=some true := by
        intro e l
        rw [Board4.spell,List.append_assoc,List.getElem?_append_right (by simp),
          List.getElem?_append_left (by simp;omega)]
        simp only [List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_replicate]
        rw [if_pos (by omega)]
      exact ⟨z,t 0 (by omega),t 1 (by omega)⟩
    obtain ⟨i,a,b⟩ := Two.spell h
    refine ⟨z+o+i,?_,?_⟩
    · rw [Board4.spell,List.getElem?_append_right (by simp)]
      simpa [show z+o+i-(z+o)=i by omega] using a
    · rw [Board4.spell,List.getElem?_append_right (by simp;omega)]
      simpa [show z+o+i+1-(z+o)=i+1 by omega] using b

/-- two cyclically adjacent ones -/
def Pair (x : W) := ∃ a, x a=true ∧ x (a+1)=true

theorem Pair.rot {x : W} (p : Per x n) (h : Pair x) (hn : 0<n) (i : Nat) : Pair (R x i) := by
  have t : ∀ k a, x (n*k+a)=x a := by
    intro k
    induction k with
    | zero => intro a;simp
    | succ k ih =>
      intro a
      rw [show n*(k+1)+a=n+(n*k+a) by rw [Nat.mul_succ];omega,p.atAdd,ih]
  obtain ⟨a,u,v⟩ := h
  have b : i≤n*i := Nat.le_mul_of_pos_left i hn
  refine ⟨n*i-i+a,?_,?_⟩
  · show x (i+(n*i-i+a))=true
    rw [show i+(n*i-i+a)=n*i+a by omega,t];exact u
  show x (i+(n*i-i+a+1))=true
  rw [show i+(n*i-i+a+1)=n*i+(a+1) by omega,t];exact v

theorem Two.pair {X : Z} (h : Two X) (s : X.sum=n) (hn : 0<n) : Pair (stream hn (zw n X)) := by
  obtain ⟨i,a,b⟩ := h.spell
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp b
  rw [spell_length,s] at l
  refine ⟨i,?_,?_⟩
  · simp [stream,zw,RunWords.toWord,Nat.mod_eq_of_lt (show i<n by omega),List.getD_eq_getElem?_getD,a]
  simp [stream,zw,RunWords.toWord,Nat.mod_eq_of_lt l,List.getD_eq_getElem?_getD,b]

theorem fineOf {a b : Word n} (e : OrbAdj hn a b) (p : Pair (stream hn a)) (q : Pair (stream hn b)) :
    FineAdj hn a b := by
  obtain ⟨i,j,e⟩ := e
  have go : ∀ {c : Word n} (k), Pair (stream hn c) → ¬Spaced n (stream hn (rot hn c k)) := by
    intro c k h
    rw [stream_rot]
    obtain ⟨u,v,w⟩ := h.rot (DD.periodic hn c) hn k
    exact Opus02.notSpacedPair ((DD.periodic hn c).rot k) hn v w
  exact ⟨i,j,e,fun s => (go i p s).elim,fun s => (go j q s).elim⟩

/-! ### The words of the board -/
def TwoE (e : Z×Z) : Prop := Two e.1 ∧ Two e.2
def TwoC (c : Chain) : Prop := Two c.src ∧ Two c.sink ∧ ∀ e∈c.steps, TwoE e

theorem run1_two {k : Nat} {f : Nat → Z} (h : ∀ i, i<k → TwoE (lb (f i))) : ∀ e∈run1 k f, TwoE e := by
  intro e m
  obtain ⟨i,l,rfl⟩ := List.mem_map.mp m
  exact h i (List.mem_range.mp l)
theorem run2_two {k : Nat} {f g : Nat → Z} (h : ∀ i, i<k → TwoE (lb (f i)) ∧ TwoE (lb (g i))) :
    ∀ e∈run2 k f g, TwoE e := by
  intro e m
  obtain ⟨i,l,m⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact (h i (List.mem_range.mp l)).1
  exact (h i (List.mem_range.mp l)).2
theorem app_two {l r : List (Z×Z)} (a : ∀ e∈l, TwoE e) (b : ∀ e∈r, TwoE e) : ∀ e∈l++r, TwoE e := by
  intro e m;rcases List.mem_append.mp m with m|m
  · exact a e m
  exact b e m
theorem cons_two {l : List (Z×Z)} {e : Z×Z} (a : TwoE e) (b : ∀ e∈l, TwoE e) : ∀ f∈e::l, TwoE f := by
  intro f m;rcases List.mem_cons.mp m with rfl|m
  · exact a
  exact b f m
theorem nil_two : ∀ e∈([] : List (Z×Z)), TwoE e := by intro _ h;cases h

macro "tw1" : tactic => `(tactic| (simp only [TwoE,lb,clr,Two] <;> (repeat' split) <;> simp only [Two] <;> omega))
macro "tws" : tactic => `(tactic| (repeat' first
  | exact nil_two
  | (refine app_two ?_ ?_)
  | (refine cons_two ?_ ?_)
  | (refine run1_two (fun i l => ?_))
  | (refine run2_two (fun i l => ⟨?_,?_⟩))))

theorem za_two (n17 : 17≤n) {x : Nat} (l : 2*x+3≤n) : Two (za n x) := by
  unfold za;repeat' split
  all_goals simp only [Two]
  all_goals omega
theorem zg_two (n17 : 17≤n) {x : Nat} (l : 2*x+3≤n) : Two (zg n x) := by
  unfold zg;repeat' split
  all_goals simp only [Two]
  all_goals omega

/-! ### The chains and the switches -/
theorem t2one_two : ∀ e∈t2one n, TwoE e := by unfold t2one;tws <;> tw1
theorem t2ev_two {h} (l : 4*h+5≤n) : ∀ e∈t2ev n h, TwoE e := by unfold t2ev;tws <;> tw1
theorem t2od_two {h} : ∀ e∈t2od n h, TwoE e := by unfold t2od;tws <;> tw1
theorem t2la_two {h} : ∀ e∈t2la h, TwoE e := by unfold t2la;tws <;> tw1
theorem t1a_two (n17 : 17≤n) : ∀ e∈t1a n, TwoE e := by unfold t1a;tws <;> tw1
theorem t1b_two : ∀ e∈t1b n, TwoE e := by unfold t1b;tws <;> tw1
theorem t1c_two : ∀ e∈t1c n, TwoE e := by unfold t1c;tws <;> tw1
theorem t1e_two : ∀ e∈t1e n, TwoE e := by
  unfold t1e;tws <;> (first | tw1 | (simp only [TwoE,mLo,mHi,Two] <;> omega))
theorem t1od_two {h} : ∀ e∈t1od n h, TwoE e := by unfold t1od;tws <;> tw1
theorem t1ev_two {h} : ∀ e∈t1ev n h, TwoE e := by unfold t1ev;tws <;> tw1
theorem t1sp_two {h} (h1 : 3≤h) : ∀ e∈t1sp h, TwoE e := by
  unfold t1sp;tws <;> (first | tw1 | (simp only [TwoE,wABA,wCBA,Two] <;> omega))
theorem t1hi_two {h} : ∀ e∈t1hi n h, TwoE e := by unfold t1hi;tws <;> tw1

theorem s_two (n17 : 17≤n) : TwoC (s0 n) ∧ TwoC (s1 n) := by
  refine ⟨⟨by simp [s0,sigma,Two],(za_two n17 (x:=0) (by omega) : Two (za n 0)),?_⟩,⟨by simp [s1,sigma,Two],(zg_two n17 (x:=2) (by omega) : Two (zg n 2)),?_⟩⟩
  · unfold s0;tws <;> tw1
  unfold s1;tws <;> tw1

variable {mm : Nat}
theorem t2_two (n17 : 17≤n) (o : n=2*mm+1) {c : Nat} (c2 : c+2≤mm) : TwoC (t2 n c) := by
  have hm : m n=mm := by unfold m;omega
  refine ⟨by simp [t2,xm,Two],?_,?_⟩
  · simp only [t2];split
    · exact za_two n17 (by omega)
    exact za_two n17 (by omega)
  simp only [t2,hm]
  repeat' split
  · exact t2one_two
  · exact t2ev_two (by omega)
  · exact t2la_two
  exact t2od_two

theorem t1_two (n17 : 17≤n) (o : n=2*mm+1) {c : Nat} (c2 : c+1≤mm) : TwoC (t1 n c) := by
  refine ⟨by simp [t1,xp,Two],?_,?_⟩
  · simp only [t1];repeat' split
    all_goals first
      | exact zg_two n17 (by omega)
      | exact za_two n17 (by omega)
  simp only [t1]
  repeat' split
  · exact t1a_two n17
  · exact t1b_two
  · exact t1c_two
  · exact t1e_two
  · exact t1od_two
  · exact t1ev_two
  · exact t1sp_two (by omega)
  exact t1hi_two

theorem chain_two (n17 : 17≤n) (o : n=2*mm+1) {k : Nat×Nat} (h : k∈ids mm) :
    TwoC (cid n k) ∧ (cid n k).src.sum=n ∧ (cid n k).sink.sum=n := by
  rcases mem_ids.mp h with rfl|rfl|⟨c,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · exact ⟨(s_two n17).1,by simp [cid,s0,sigma];omega,(val_za n17 o (x:=0) (by omega)).sum⟩
  · exact ⟨(s_two n17).2,by simp [cid,s1,sigma];omega,(val_zg n17 o (x:=2) (by omega) (by omega)).sum⟩
  · refine ⟨t2_two n17 o b,by simp [cid,t2,xm];omega,?_⟩
    show (t2 n c).sink.sum=n
    simp only [t2];split
    · exact (val_za n17 o (by omega)).sum
    exact (val_za n17 o (by omega)).sum
  refine ⟨t1_two n17 o b,by simp [cid,t1,xp];omega,?_⟩
  show (t1 n c).sink.sum=n
  simp only [t1];repeat' split
  all_goals first
    | exact (val_zg n17 o (by omega) (by omega)).sum
    | exact (val_za n17 o (by omega)).sum

theorem adds_ends {t : Z} : ∀ {l : List (Z×Z)} {s : Z} {z : Z×Z}, z∈adds s t l →
    (z.1=t ∨ ∃ d∈l, z.1=d.1) ∧ (z.2=s ∨ ∃ d∈l, z.2=d.2)
  | [], s, z, h => by
    have : z=(t,s) := by simpa [adds] using h
    subst this;exact ⟨.inl rfl,.inl rfl⟩
  | e::l, s, z, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨.inr ⟨e,by simp,rfl⟩,.inl rfl⟩
    obtain ⟨a,b⟩ := adds_ends h
    refine ⟨a.imp_right (fun ⟨d,m,e⟩ => ⟨d,List.mem_cons_of_mem _ m,e⟩),.inr ?_⟩
    rcases b with b|⟨d,m,b⟩
    · exact ⟨e,by simp,b⟩
    exact ⟨d,List.mem_cons_of_mem _ m,b⟩

/-- Both ends of every added edge contain two adjacent ones. -/
theorem add_pairs (n17 : 17≤n) (o : n=2*mm+1) (z : Z×Z) (h : z∈allAdds n) (hn : 0<n) :
    Pair (stream hn (zw n z.1)) ∧ Pair (stream hn (zw n z.2)) := by
  obtain ⟨c,mc,h⟩ := List.mem_flatMap.mp h
  have mc0 := mc
  rw [chains_ids o] at mc
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mc
  obtain ⟨⟨t1,t2,t3⟩,s1,s2⟩ := chain_two n17 o mk
  have val : ∀ d∈(cid n k).steps, d.1.sum=n ∧ d.2.sum=n := by
    intro d md
    obtain ⟨_,_,p,st⟩ := cut_step (hn:=hn) n17 o (List.mem_flatMap.mpr ⟨_,mc0,md⟩)
    have f := W.Step.facts (x:=d.1) (y:=d.2) st n17
    exact ⟨f.1.sum,f.2.1.sum⟩
  obtain ⟨a,b⟩ := adds_ends h
  constructor
  · rcases a with a|⟨d,m,a⟩ <;> rw [a]
    · exact t2.pair s2 hn
    exact (t3 d m).1.pair (val d m).1 hn
  rcases b with b|⟨d,m,b⟩ <;> rw [b]
  · exact t1.pair s1 hn
  exact (t3 d m).2.pair (val d m).2 hn

theorem switch_two (n17 : 17≤n) (o : n=2*mm+1) {s : Sw Z} (h : s∈switches n) :
    (Two s.a ∧ Two s.b) ∧ (Two s.c ∧ Two s.d) := by
  rcases mem_switches n17 o h with rfl|rfl|⟨h,a,b,rfl⟩|⟨c,a,b,rfl⟩
  · simp [sig,Two]
  · simp [msw,mLo,mHi,Two]
  · unfold rsw wCAA wCAB wCBB wCBA;simp only [Two];omega
  · unfold lam;refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> (try split) <;> simp only [Two] <;> omega
end Board4

import Iteration
import Support
namespace DD
variable {x y : W} {k n : Nat}

theorem restore (h : Next (k+1) x y) (nx : Nonzero x) :
    OriginalNext (k+1) (R x k) (R y k) := by
  have ny := nzAbove h.lt
  have a := h.sx.last h.px nx
  have b := h.sy.last h.py ny
  refine ⟨h.pos,h.px.rot _,h.py.rot _,h.sx.top h.px nx,h.sy.top h.py ny,
    (eq1 a b).down (oneP a) ?_,?_⟩
  · rw [rr,rr,show R x (k+1)=x from h.px,show R y (k+1)=y from h.py]
    exact h.lt
  intro z p big i j
  have u := lead1 b i.le
  have s := big.bottom p ⟨0,u⟩
  have l := (eq1 u a).shrink (oneP u) j
  have r := (eq1 b u).shrink (oneP b) i
  rw [rr,show R x (k+1)=x from h.px] at l
  rw [rr,show R y (k+1)=y from h.py] at r
  exact h.gap _ (p.rot _) s l r

/-- The only additional edges allowed in the initial route. -/
def Jump (hn : 0<n) (a b : Word n) : Prop :=
  let A := R (stream hn a) (n-1)
  let B := R (stream hn b) (n-1)
  OriginalNext n A B ∧ ∃ t, Root A (t+1) ∧ t+1<n ∧ P A (t+1)=true ∧ B=flip A (t+1) t

def Provisional (hn : 0<n) (a b : Word n) : Prop :=
  OrbAdj hn a b ∨ Jump hn a b ∨ Jump hn b a

theorem startEdge (hn : 0<n) (a b : Word n)
    (h : Next n (stream hn a) (stream hn b)) : Provisional hn a b := by
  by_cases g : Nonzero (stream hn a)
  · cases n with
    | zero => omega
    | succ k =>
      have t := restore h g
      obtain ⟨d,r⟩ := t.px.root t.pos
      have pos := r.1
      cases d with
      | zero => omega
      | succ d =>
        rcases successorClassification t r with f|f
        · left;refine ⟨k,k,?_⟩;rwa [stream_rot,stream_rot]
        exact Or.inr (Or.inl ⟨t,d,r,f⟩)
  left
  refine ⟨0,0,?_⟩
  rw [rot_nil,rot_nil]
  apply forward h
  intro i _ _ _
  have z : ∀ j, P (stream hn a) j=false := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have B : stream hn a j=false := Bool.eq_false_iff.mpr (fun t => g ⟨j,t⟩)
      rw [P,ih,B];rfl
  exact z i

theorem routeOfWalk {α : Type} {E : α → α → Prop} {l : List α}
    (ne : l≠[]) (w : Walk E l) : ∃ a b, Route E a l b := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => exact ⟨x,x,.one _⟩
    | cons y l =>
      have edge := w x y [] l rfl
      obtain ⟨a,b,p⟩ := ih (by simp) (fun u v j k e => w u v (x::j) k (by simp [e]))
      obtain ⟨t,T⟩ := p.cons
      have h := (List.cons.inj T).1
      subst a
      exact ⟨_,_,(Route.one x).join edge p⟩

def Ordered (hn : 0<n) (l : List (Word n)) :=
  (∀ b, b ∈ l ↔ Small (stream hn b)) ∧
  l.Pairwise (fun a b => value (stream hn a) n < value (stream hn b) n)

/-- The original order spans, with every step either an actual edge or
one of the classified jumps. This statement has no repair assumption. -/
theorem initialRoute (hn : 0<n) :
    ∃ l a b, Ordered hn l ∧ Spans hn 0 l ∧ Route (Provisional hn) a l b := by
  obtain ⟨l,m,s,w⟩ := brgc hn
  let L := l.map (takeBits n)
  have mem : ∀ b, b ∈ L ↔ Small (stream hn b) := by
    intro b
    rw [show L=l.map (takeBits n) from rfl,List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩
      rw [periodic_take hn ((m x).mp h).1]
      exact ((m x).mp h).2
    exact fun h => ⟨_,(m _).mpr ⟨periodic hn b,h⟩,readback hn b⟩
  have sorted : L.Pairwise (fun a b => value (stream hn a) n < value (stream hn b) n) := by
    unfold L
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ s
    intro a b ha hb lt
    rwa [periodic_take hn ((m _).mp ha).1,periodic_take hn ((m _).mp hb).1]
  have cov : ∀ a : Word n, rep hn a ∈ L.map (rep hn) := by
    intro a
    obtain ⟨i,_,e,t⟩ := rep_spec hn a
    exact List.mem_map.mpr ⟨rot hn a i,(mem _).mpr (by rwa [stream_rot,←e]),rep_rot _⟩
  have ne : L≠[] := by
    intro h
    have C := cov (fun _ => false)
    simp [h] at C
  have edges : Walk (Provisional hn) L := by
    intro a b u v eq
    obtain ⟨p,q,r,t,z⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x,y,rfl,rfl,f⟩ := List.map_eq_cons_iff.mp z
    obtain ⟨c,d,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp f
    have g := w x c p d r
    apply startEdge
    rwa [periodic_take hn g.px,periodic_take hn g.py]
  obtain ⟨a,b,z⟩ := routeOfWalk ne edges
  refine ⟨L,a,b,⟨mem,sorted⟩,⟨?_,?_,fun x _ => cov x⟩,z⟩
  · change (L.map (rep hn)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ sorted
    intro a b ha hb lt eq
    have F : ∀ x, x∈L → rep hn x=stream hn x := by
      intro x v
      simpa using rep_eq hn x 0 (by simpa using (mem x).mp v)
    rw [F a ha,F b hb] at eq
    rw [eq] at lt;omega
  intro a _
  refine ⟨Nat.zero_le _,?_⟩
  simpa using (List.length_filter_le a (List.finRange n))

theorem P17_reduction (hn : 0<n)
    (build : ∀ l a b, Ordered hn l → Route (Provisional hn) a l b →
      ∃ keep, Plan l a b (OrbAdj hn) keep (Provisional hn)) :
    ∃ l, Code hn l := by
  obtain ⟨l,a,b,O,S,R⟩ := initialRoute hn
  obtain ⟨_,plan⟩ := build l a b O R
  exact P17_from_plan S R plan
end DD

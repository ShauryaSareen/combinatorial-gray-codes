import Queue
namespace DD.Blocks
variable {n : Nat} {hn : 0<n} {l : List (Word n)} {a b : Word n} {q : List (Job n)} {J K : Job n}

def Marked (J : Job n) (w : W) :=
  J.D.Endpoint J.m w ∧ J.D.Zone J.m w ∧ Big w ∧ Per w n

def Safe (n : Nat) (w : W) :=
  Big w ∧ Per w n ∧ Nonzero w ∧ ∀ J : Job n, ¬ J.D.Zone J.m w

def Track (q : List (Job n)) (w : W) := (∃ K∈q, Marked K w) ∨ Safe n w

open Classical in
noncomputable def keep (q : List (Job n)) (x : Word n) : Bool :=
  decide (∃ w, Track q w ∧ tag n w=x)

theorem retained {x : Word n} :
    keep q x=true ↔ ∃ w, Track q w ∧ tag n w=x := by simp [keep]

theorem more {x : Word n} (h : keep q x=true) : keep (J::q) x=true := by
  obtain ⟨w,g,rfl⟩ := retained.mp h
  refine retained.mpr ⟨w,?_,rfl⟩
  rcases g with ⟨K,k,m⟩|s
  · exact Or.inl ⟨K,List.mem_cons_of_mem _ k,m⟩
  exact Or.inr s

theorem clearZone {w : W} (s : Sorted (J::q)) (u : Unique (J::q))
    (z : J.D.Zone J.m w) (p : Per w n) : keep q (tag n w)=false := by
  apply Bool.eq_false_iff.mpr
  intro f
  obtain ⟨y,g,t⟩ := retained.mp f
  have P : Per y n := by
    rcases g with ⟨K,k,m⟩|s
    · exact m.2.2.2
    exact s.2.1
  have eq : y=w := by
    have a := J.jump.pos
    calc
      y = R (stream a (tag n y)) (n-1) := (untag a P).symm
      _ = w := by rw [t];exact untag a p
  subst y
  rcases g with ⟨K,k,e,Z,b,_⟩|a
  case inr => exact a.2.2.2 J z
  have ord := (List.pairwise_cons.mp s).1 K k
  have ne := (List.pairwise_cons.mp u).1 K k
  rcases Nat.eq_or_lt_of_le ord with h|h
  · obtain ⟨i,m,D,v,_,d⟩ := J
    obtain ⟨j,t,E,_,_,f⟩ := K
    change j=i at h;subst j
    have tm := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (f.symm.trans d)
    have g : t=m := by omega
    subst t
    exact D.sameLength E (fun c => ne (congrArg (tag n) c)) v z Z
  exact K.D.separate J.D h J.size K.even (K.len.symm.trans J.len) b
    (by have r := J.len;exact Eq.mp (congrArg (Per w) r) p) e z

def Local (hn : 0<n) :=
  ∀ (J : Job n) (q : List (Job n)), Sorted (J::q) → Unique (J::q) →
  ∀ l a b (m : List (Word n)), Ordered hn l → m.Perm l → Preserves (keep (J::q)) l m →
    Route (Allow hn (J::q)) a m b → Pieces (Allow hn q) (keep q) a m b

theorem scheduledPlan (step : Local hn) (ord : Ordered hn l)
    (s : Sorted q) (u : Unique q) :
    Plan l a b (OrbAdj hn) (keep q) (Allow hn q) := by
  induction q with
  | nil =>
    have e : Allow hn []=OrbAdj hn := by funext a b;simp [Allow]
    rw [e];exact .done
  | cons J q ih =>
    apply Plan.step (next:=keep q) (F:=Allow hn q) _ (symmetry hn q)
      (fun m => step J q s u l a b m ord)
      (ih (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp u).2)
    intro x f
    exact more f

theorem oddFromLocal (hn : 0<n) (odd : n%2=1) (step : Local hn) : ∃ l, Code hn l := by
  apply jobReduction hn odd
  intro l a b O _
  obtain ⟨q,u,s,c⟩ := queue O
  rw [covered hn c]
  exact ⟨_,scheduledPlan step O s u⟩
end DD.Blocks

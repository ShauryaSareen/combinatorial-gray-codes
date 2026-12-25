import Matching
import Shortest
open DD Flux BandFlow Merge
namespace Universal
variable {V : Type} {A B : List V} {F T : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop}
def Cover (A B : List V) (G : V → V → Prop) (F : List (Arc V)) :=
  Twice A B F ∧ ∀ e∈F,G e.1 e.2

theorem Cover.ends (h : Cover A B G F) {e : Arc V} (m : e∈F) :
    e.1∈A++B ∧ e.2∈A++B := by
  have a := h.1.1.subset (List.mem_map_of_mem m)
  have b := h.1.2.subset (List.mem_map_of_mem m)
  simp only [List.mem_append,or_self] at a b
  exact ⟨List.mem_append.mpr (.inl a),List.mem_append.mpr (.inr b)⟩

def Peak (A B : List V) (G : V → V → Prop) (F : List (Arc V)) :=
  Cover A B G F ∧ ∀ T,Cover A B G T → rk T≤rk F

def Extremal (A B : List V) (G : V → V → Prop) (F : List (Arc V)) (q : V → Prop) :=
  Peak A B G F ∧ Closed q F ∧ NonemptyOn (A++B) q ∧
  ∀ T p,Peak A B G T → Closed p T → NonemptyOn (A++B) p → mass (A++B) q≤mass (A++B) p

theorem maximize (h : Cover A B G F) : ∃ T,Peak A B G T := by
  have bd (L : List (Arc V)) (p : Cover A B G L) : rk L≤(A++A).length := by
    have t := p.1.1.length_eq
    rw [List.length_map] at t
    exact Nat.le_trans (rk_bound L) (Nat.le_of_eq t)
  induction u : (A++A).length-rk F using Nat.strongRecOn generalizing F with
  | ind n ih =>
    by_cases k : ∀ T, Cover A B G T → rk T≤rk F
    · exact ⟨_,h,k⟩
    obtain ⟨T,b⟩ := Classical.not_forall.mp k
    have a : Cover A B G T := Classical.byContradiction (fun x => b (fun y => (x y).elim))
    have := bd T a
    have := Nat.lt_of_not_ge (fun w => b (fun _ => w))
    exact ih _ (by omega : (A++A).length-rk T<n) a rfl

theorem choose (b : Peak A B G F) (c : Closed q F) (ne : NonemptyOn (A++B) q) :
    ∃ T p, Extremal A B G T p := by
  induction ht : mass (A++B) q using Nat.strongRecOn generalizing q F with
  | ind k ih =>
    by_cases h : ∃ T p, Peak A B G T ∧ Closed p T ∧
        NonemptyOn (A++B) p ∧ mass (A++B) p<k
    · obtain ⟨T,p,z,y,x,w⟩ := h
      exact ih _ w z y x rfl
    refine ⟨_,_,b,c,ne,?_⟩
    intro T p z y x
    rw [ht];exact Nat.le_of_not_gt (fun l => h ⟨_,_,z,y,x,l⟩)

theorem indivisible (t : Extremal A B G F q) {x y : V} (mx : x∈A++B) (my : y∈A++B)
    (qx : q x) (qy : q y) : Tied F (x,y) := by
  have ge (a b : V) (ma : a∈A++B) (mb : b∈A++B) (qa : q a) (qb : q b)
      (p : V → Prop) (cl : Closed p F) (pa : p a) : p b := by
    apply Classical.byContradiction;intro pb
    let l := fun v => q v ∧ p v
    have k : Closed l F := fun v mv => and_congr (t.2.1 v mv) (cl v mv)
    have d : mass (A++B) l < mass (A++B) q :=
      lessMass (fun _ z => z.1) mb qb (fun z => pb z.2)
    exact Nat.not_le_of_lt d (t.2.2.2 _ l t.1 k ⟨a,ma,qa,pa⟩)
  exact fun p cl => ⟨ge _ _ mx my qx qy p cl,ge _ _ my mx qy qx p cl⟩

variable {n r : Nat} {hn : 0<n}

theorem size {S : List (Word n)} (lo : 5≤n) (lr : 1≤r) (hr : 2*r<n)
    (sp : Spans hn r S) : 3≤S.length := by
  obtain ⟨x,y,bx,yy,e⟩ := firstEdge hn hr
  obtain ⟨k,t,p,q,h,b⟩ := periodCap hn x
  have wt := repeated h t
  rw [←q,ones_weight] at wt
  have sk : 2≤k := by
    by_cases a : k=1
    · rw [a,Nat.one_mul] at q
      by_cases z : ones (stream hn x) k=0
      · rw [z,Nat.zero_mul] at wt;unfold band at bx;omega
      have := Nat.mul_le_mul_right t (show 1≤ones (stream hn x) k by omega)
      unfold band at bx;omega
    omega
  obtain ⟨L,nd,lb,_,m⟩ := available hr bx
  have existsZ : ∃ i∈L, rep hn (changeBit x i) ≠ rep hn y := by
    apply Classical.byContradiction;intro no
    have sub : L ⊆ hits hn x y := by
      intro i j
      exact memHits.mpr (Classical.byContradiction fun v => no ⟨i,j,v⟩)
    have := sizeBound nd sub
    have := b y
    have := Nat.mul_le_mul_right t sk
    omega
  obtain ⟨i,u,v⟩ := existsZ
  have yx : rep hn x≠rep hn y := by
    intro eq;have := wt_eq eq;have := wt_step e;omega
  have zx : rep hn x≠rep hn (changeBit x i) := by
    intro eq;have := wt_eq eq
    have z := changeWeight x i
    cases o : x i
    · have := z.2 o;omega
    have := z.1 o;omega
  have z : [rep hn x,rep hn y,rep hn (changeBit x i)] ⊆ S.map (rep hn) := by
    intro a g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · exact sp.2.2 _ bx
    · exact sp.2.2 _ yy
    exact sp.2.2 _ (m i u)
  have := sizeBound (by simp [yx,zx,Ne.symm v]) z
  simpa using this

/-- Allows two copies of an edge. No initial simple factor or freeness assumption. -/
theorem reduction (lo : 5≤n) (odd : n%2=1) (lr : 1≤r) (hr : 2*r<n)
    (no : ¬BandCycle hn r) :
    ∃ A B F q, Spans hn r (A++B) ∧
      (∀ a∈A, weight a%2=0) ∧ (∀ b∈B, weight b%2=1) ∧ Extremal A B (OrbAdj hn) F q ∧
      NonemptyOn (A++B) (fun x => ¬q x) := by
  obtain ⟨A,B,s,ea,ob⟩ := parts hn r
  obtain ⟨M,l,u,g⟩ := Ladder.matching odd s ea ob
  have c : Cover A B (OrbAdj hn) (M++M) := by
    refine ⟨⟨by rw [List.map_append];exact l.append l,by rw [List.map_append];exact u.append u⟩,?_⟩
    intro e m;exact g e (by simpa using m)
  obtain ⟨x,_,bx,_⟩ := firstEdge hn hr
  obtain ⟨a,m,_⟩ := List.mem_map.mp (s.2.2 _ bx)
  obtain ⟨W,b⟩ := maximize c
  obtain ⟨F,q,t⟩ := choose b (q:=fun _ => True) (fun _ _ => Iff.rfl) ⟨a,m,trivial⟩
  refine ⟨A,B,F,q,s,ea,ob,t,?_⟩
  apply Classical.byContradiction;intro e
  have allq (v) (mv : v∈A++B) : q v := Classical.byContradiction (fun z => e ⟨v,mv,z⟩)
  have j : Joined (A++B) F := by
    intro p cl i mi y my pi
    exact (indivisible t mi my (allq i mi) (allq y my) p cl).mp pi
  exact no (X09_from_switches s (size lo lr hr s) .fixed t.1.1.1 j t.1.1.2)
end Universal
#print axioms Universal.reduction

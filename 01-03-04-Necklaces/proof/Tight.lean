import Reserve
open Flux BandFlow
namespace Reserve
variable {V : Type} {A B : List V} {L : List (Cell V)}
def outgoing (l : List (Cell V)) (p : Cut V) := total (fun e => step p e.1 * e.2) l

theorem cutIdentity (p : Cut V) (l : List (Cell V)) :
    outgoing l p-outgoing l (neg p)=cost (val p) l := by
  unfold outgoing
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨x,y⟩,k⟩ := e
    have h : step p (x,y)-step (neg p) (x,y)=val p x-val p y := by
      cases u : p x <;> cases v : p y <;> simp [step,val,neg,u,v]
    rw [total,total,cost,←h,Int.mul_sub,Int.mul_comm k,Int.mul_comm k]
    dsimp only
    omega

theorem cutBounds {D : Int} (p : Cut V)
    (b : ∀ e∈L, 0<e.2 ∧ 3*e.2≤D) :
    0≤outgoing L p ∧ (0<cap p (strip L) → 0<outgoing L p) ∧
    3*outgoing L p≤D*cap p (strip L) := by
  induction L with
  | nil => simp [outgoing,total,strip,cap]
  | cons e l ih =>
    have q := ih (fun z m => b z (List.mem_cons_of_mem _ m))
    have t := b _ List.mem_cons_self
    simp only [outgoing,total,strip,List.map_cons,cap,Int.mul_add] at q ⊢
    by_cases u : step p e.1 = 0
    · simp only [u,Int.zero_mul,Int.mul_zero] at *
      omega
    have v : step p e.1 = 1 := by unfold step at *;split <;> simp_all
    simp only [v,Int.one_mul,Int.mul_one] at *
    omega

theorem totalOnes (l : List V) : total (val (fun _ => true)) l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,ih];simp [val,Int.add_comm]

theorem demandSizes {D : Int} (pos : 0<D) (h : Demand A B D L) : A.length=B.length := by
  let p : Cut V := fun _ => true
  have t : cost (val p) L=0 := by
    clear h
    induction L with
    | nil => rfl
    | cons e l ih => simp [cost,ih,p,val]
  have z := h (val p)
  rw [t] at z
  have e := Int.eq_of_mul_eq_mul_left (show D ≠ 0 by omega) (z.symm.trans (Int.mul_zero D).symm)
  simp only [p,totalOnes] at e
  omega

theorem fromDemand {D : Int} (pos : 0<D) (dem : Demand A B D L)
    (b : ∀ e ∈ L, 0<e.2 ∧ 3*e.2≤2*D)
    (subtour : ∀ p, diff A B p=0 → 0<cap (neg p) (strip L) →
      2*D ≤ outgoing L p+outgoing L (neg p)) :
    FlowCuts A B (strip L) (2*D) (outgoing L) := by
  refine ⟨by omega,fun p => (cutBounds p b).1,fun p => (cutBounds p b).2.1,
    fun p => (cutBounds p b).2.2,?_,subtour⟩
  intro p
  rw [cutIdentity,dem,diff];ac_rfl

theorem bigCap {n r D : Nat} {w : Nat → Nat}
    (s : Radial n r D w) (lo : 11≤n) (i : Nat) : 6*w i≤D := by
  by_cases z : w i=0
  · simp [z]
  obtain ⟨a,b⟩ := (s.support i).mp (by omega)
  by_cases k : 6≤n-i
  · have := Nat.mul_le_mul_right (w i) k
    have := s.degree i a (by omega)
    omega
  have e := s.degree (i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at e
  have := Nat.mul_le_mul_right (w i) (show 6≤i+1 by omega)
  omega


theorem capPerm {E F : List (Arc V)} (g : E.Perm F) (p : Cut V) : cap p E=cap p F := by
  induction g with
  | nil => rfl
  | cons _ _ ih => rw [cap,cap,ih]
  | swap => simp only [cap];omega
  | trans _ _ ih jh => exact ih.trans jh

theorem initialPart {E R : List (Arc V)} (nd : R.Nodup) (sub : R ⊆ E) :
    ∃ T, (R++T).Perm E := by
  classical
  induction R generalizing E with
  | nil => exact ⟨E,.refl _⟩
  | cons e R ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp nd
    have s : R ⊆ E.erase e := by
      intro a g
      have n : a≠e := fun t => m (t ▸ g)
      exact (List.mem_erase_of_ne n).mpr (sub (List.mem_cons_of_mem _ g))
    obtain ⟨T,w⟩ := ih h s
    exact ⟨T,(w.cons e).trans (List.perm_cons_erase (sub List.mem_cons_self)).symm⟩

theorem pairMatrix {D : Nat} {w : V → V → Nat}
    (ns : (A++B).Nodup) (hd : 0<D)
    (rows : ∀ x ∈ A, total (fun y => (w x y:Int)) B = (D:Int))
    (cols : ∀ y ∈ B, total (fun x => (w x y:Int)) A = (D:Int))
    (sm : ∀ x ∈ A, ∀ y ∈ B, 3*w x y ≤ D)
    (subtour : ∀ p, diff A B p=0 → 0<cap (neg p) (strip (active (box A B w))) →
      2*(D:Int) ≤ outgoing (active (box A B w)) p+outgoing (active (box A B w)) (neg p))
    {G : V → V → Prop} (supp : ∀ x ∈ A, ∀ y ∈ B, 0<w x y ↔ G x y)
    (R : List (Arc V)) (nd : R.Nodup) (lim : R.length≤2)
    (ok : ∀ e ∈ R, e.1∈A ∧ e.2∈B ∧ G e.1 e.2) :
    ∃ F, R ⊆ F ∧ Factor A B G F := by
  let L := active (box A B w)
  have pos : (0:Int)<D := by omega
  have dem : Demand A B (D:Int) L := by
    intro p
    have k : ∀ e∈box A B w, 0≤e.2 := by
      intro e m;have z := (memBox.mp m).2.2;omega
    unfold L
    rw [activeCost _ _ k,boxCost,total_eq _ (fun x => (D:Int)*p x) A
        (by intro x m;rw [rows _ m,Int.mul_comm]),
      total_eq _ (fun y => (D:Int)*p y) B (by intro y m;rw [cols _ m,Int.mul_comm]),
      totalMul,totalMul,←Int.mul_sub]
    ac_rfl
  have b : ∀ e ∈ L, 0<e.2 ∧ 3*e.2≤2*(D:Int) := by
    intro e m
    obtain ⟨z,k⟩ := List.mem_filter.mp m
    obtain ⟨a,c,u⟩ := memBox.mp z
    have := sm _ a _ c
    exact ⟨of_decide_eq_true k,by omega⟩
  have h := fromDemand pos dem b subtour
  have eq (e : Arc V) : e∈strip L ↔ e.1∈A ∧ e.2∈B ∧ G e.1 e.2 := by
    constructor
    · intro m
      obtain ⟨t,z,rfl⟩ := List.mem_map.mp m
      have k := (b _ z).1
      obtain ⟨i,j,u⟩ := memBox.mp (List.mem_filter.mp z).1
      exact ⟨i,j,(supp _ i _ j).mp (by omega)⟩
    rintro ⟨i,j,g⟩
    have := (supp _ i _ j).mpr g
    have v : (e,2*(w e.1 e.2:Int)) ∈ L :=
      List.mem_filter.mpr ⟨memBox.mpr ⟨i,j,rfl⟩,decide_eq_true (by dsimp only;omega)⟩
    exact List.mem_map_of_mem (f:=Prod.fst) v
  have sub : R ⊆ strip L := fun {e} m => (eq e).mpr (ok _ m)
  obtain ⟨E,g⟩ := initialPart nd sub
  have j : FlowCuts A B (R++E) (2*(D:Int)) (outgoing L) := by
    unfold L
    exact ⟨h.pos,h.nonneg,fun p m => h.support p (by rwa [←capPerm g]),
      fun p => by rw [capPerm g];exact h.small p,h.balance,
      fun p z m => h.crossing p z (by rwa [←capPerm g])⟩
  obtain ⟨na,nb,_⟩ := List.nodup_append.mp ns
  have sl : L.Sublist (box A B w) := List.filter_sublist
  have nn := (sl.map Prod.fst).nodup (stripND na nb)
  obtain ⟨T,_,q⟩ := reserveTwo (G:=G) ns (demandSizes pos dem) (g.nodup_iff.mpr nn)
    (fun e m => (eq _).mp (g.subset m)) j lim
  exact ⟨_,List.subset_append_left _ _,q⟩


open DD
theorem bandPair {n r D : Nat} {hn : 0<n} {w : Nat → Nat} {A B : List (Word n)}
    (lo : 11≤n) (s : Radial n r D w) (sp : Spans hn r (A++B))
    (free : ∀ a, band r a → Free hn a)
    (parA : ∀ a ∈ A, weight a%2=0) (parB : ∀ b ∈ B, weight b%2=1)
    (subtour : let M := active (box A B (adjMass hn w))
               ∀ p, diff A B p=0 → 0<cap (neg p) (strip M) →
                  2*(D:Int) ≤ outgoing M p+outgoing M (neg p))
    (R : List (Arc (Word n))) (nd : R.Nodup) (lim : R.length≤2)
    (ok : ∀ e ∈ R, e.1∈A ∧ e.2∈B ∧ OrbAdj hn e.1 e.2) :
    ∃ F, R ⊆ F ∧ Factor A B (OrbAdj hn) F := by
  obtain ⟨l,c,_,g⟩ := bandMatrix s sp free parA parB
  apply pairMatrix (nodup_map sp.1) s.pos l c _ subtour g R nd lim ok
  intro x m y _
  have h := hitCap (y:=y) (free x (sp.2.1 _ (by simp [m])))
  unfold adjMass
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 3*(hits hn x y).length ≤6 by omega))
    (bigCap s lo _)
end Reserve

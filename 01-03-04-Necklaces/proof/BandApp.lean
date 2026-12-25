import Unified
import AlphabetApp
import FinePivot
import PivotFive

/-! Application 2. Band cycles over larger alphabets. `Level p q r` is the set of words on the digits
0,...,p+q+1 with at least r and at most n-r digits above p. For p=0, q=0 it would be the binary band. -/
namespace DD
/-- `dist x y d=1` as an explicit edge (as in Terminals.lean and BinaryBridge.lean). -/
theorem edgeOfDist {x y : W} {d : Nat} (h : dist x y d=1) : Edge x y d := by
  have zero : ∀ k, dist x y k=0 → ∀ i, i<k → x i=y i := by
    intro k
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro g i le
      rw [dist] at g
      split at g
      · by_cases u : i=k
        · subst i; assumption
        exact ih (by omega) i (by omega)
      omega
  induction d with
  | zero => simp [dist] at h
  | succ d ih =>
    rw [dist] at h
    split at h
    · obtain ⟨j,b,p,r⟩ := ih (by omega)
      refine ⟨j,by omega,p,?_⟩
      intro i g t
      by_cases u : i=d
      · subst i; assumption
      exact r i (by omega) t
    exact ⟨d,by omega,by assumption,fun i a g => zero d (by omega) i (by omega)⟩
end DD

namespace W1
open Classical
noncomputable section
variable {n p q r : Nat}

def BandW (r : Nat) (x : W n) := Bin x ∧ r≤wt x ∧ wt x≤n-r
def Level (p q r : Nat) : W n → Prop := Over p q (BandW r)

def nat (a : DD.Word n) : W n := fun i => (a i).toNat

theorem wtNat (a : DD.Word n) : wt (nat a)=DD.weight a := by
  unfold wt nat DD.weight
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases a i <;> simp [Nat.add_comm]

theorem natBin (a : DD.Word n) : Bin (nat a) := fun i => by unfold nat;cases a i <;> simp

theorem ofBin {x : W n} (b : Bin x) : ∃ a : DD.Word n, nat a=x := by
  refine ⟨fun i => decide (x i=1),?_⟩
  funext i;have := b i
  by_cases h : x i=1
  · simp [nat,h]
  simp [nat,show x i=0 by omega]

variable {hn : 0<n} {o : n%2=1}

theorem natRot (a b : DD.Word n) (k : Nat) (e : DD.rot hn b k=a) : (full hn o).R (nat a) (nat b) :=
  ⟨k,fun i => by rw [←e];rfl⟩

theorem natRep {a b : DD.Word n} (e : (full hn o).R (nat a) (nat b)) : DD.rep hn a=DD.rep hn b := by
  obtain ⟨k,g⟩ := e
  have e : DD.rot hn b k=a := by
    funext i
    have e' : (a i).toNat=(DD.rot hn b k i).toNat := g i
    cases h : a i <;> cases h' : DD.rot hn b k i <;> simp [h,h'] at e' ⊢
  rw [←e,DD.rep_rot]

/-- One changed bit, as a unit step. -/
theorem natStep {a b : DD.Word n} (h : DD.Edge (DD.stream hn a) (DD.stream hn b) n) :
    Step (nat a) (nat b) := by
  obtain ⟨i,l,ne,t⟩ := h
  let k : Fin n := ⟨i,l⟩
  have neq : a k≠b k := by rw [←DD.streamAt (hn:=hn) a k,←DD.streamAt (hn:=hn) b k];exact ne
  have same : ∀ j, j≠k → a j=b j := by
    intro j h
    have h' := t j.val j.isLt (fun e => h (Fin.ext e))
    rwa [DD.streamAt,DD.streamAt] at h'
  by_cases h : a k=false
  · have g : b k=true := by cases e : b k <;> simp [e,h] at neq ⊢
    exact .inl ⟨k,by simp [nat,h,g],fun j e => by simp [nat,same j e]⟩
  have ha : a k=true := by cases e : a k <;> simp [e] at h ⊢
  have hb : b k=false := Bool.eq_false_iff.mpr (fun e => neq (ha.trans e.symm))
  exact .inr ⟨k,by simp [nat,ha,hb],fun j e => by simp [nat,same j e]⟩

/-- The literal binary step together with Property S at the word being left. -/
def Oriented (G : Wheel n) (x y : W n) :=
  Step x y ∧ ((∃ i, x i=0) → (∃ i, y i≠0) → MonoSupport G x → Up x y)

theorem fineOriented {a b : DD.Word n} (f : DD.FineStep hn a b) :
    Oriented (full hn o) (nat a) (nat b) := by
  refine ⟨natStep f.1,?_⟩
  rintro ⟨u,au⟩ ⟨v,bv⟩ mono
  rcases natStep f.1 with g|g
  · exact g
  exfalso
  obtain ⟨k,s,t⟩ := g
  have bk : b k=false := by have := natBin a k;unfold nat at *;cases h : b k <;> simp_all
  have ak : a k=true := by unfold nat at *;cases h : a k <;> simp_all
  have bv' : b v=true := by unfold nat at bv;cases h : b v <;> simp_all
  have vk : v≠k := by rintro rfl;rw [bk] at bv';contradiction
  have av : a v=true := by
    have := t v vk;unfold nat at this;cases h : a v <;> simp_all
  have one : DD.SupportOrbit hn a := by
    intro i j ai aj
    obtain ⟨d,g,r⟩ := mono i j (by simp [nat,ai]) (by simp [nat,aj])
    refine ⟨d,?_,?_⟩
    · funext l
      have h' : (DD.rot hn a d l).toNat=(a l).toNat := g l
      cases e : DD.rot hn a d l <;> cases e' : a l <;> simp [e,e'] at h' ⊢
    change (i.val+d)%n=j.val
    rw [Nat.add_comm];exact congrArg Fin.val r
  have off : a u=false := by unfold nat at au;cases h : a u <;> simp_all
  obtain ⟨m,am,bm,w⟩ := f.adds (DD.spacedOf one ⟨v,k,vk,av,ak⟩ ⟨u,off⟩)
  have mk : k≠m := by rintro rfl;rw [ak] at am;contradiction
  have := w k mk
  rw [ak,bk] at this;contradiction

/-- Lift the representatives in a route to one list of literal words. -/
theorem literal {A : DD.Word n → DD.Word n → Prop} {S : W n → W n → Prop}
    (al : ∀ a b, A a b → ∀ k, ∃ t, S (nat (DD.rot hn a k)) (nat (DD.rot hn b t)))
    {l : List (DD.Word n)} (a : DD.Word n) (w : DD.Walk A (a::l)) (nd : ((a::l).map (DD.rep hn)).Nodup)
    (k : Nat) :
    ∃ c m j, Road S (nat (DD.rot hn a k)) (nat (DD.rot hn c j)) m ∧ (a::l).getLast? = some c ∧
      m.length=l.length+1 ∧
      (∀ x∈m, ∃ c∈a::l, ∃ i, x=nat (DD.rot hn c i)) ∧
      (∀ c∈a::l, ∃ x∈m, ∃ i, x=nat (DD.rot hn c i)) ∧
      m.Pairwise (fun x y => ¬(full hn o).R x y) := by
  induction l generalizing a k with
  | nil =>
    exact ⟨a,_,k,.one _,rfl,rfl,by simpa using ⟨k,rfl⟩,by simpa using ⟨k,rfl⟩,by simp⟩
  | cons b l ih =>
    obtain ⟨t,g⟩ := al a b (w a b [] l rfl) k
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨c,m,j,r,last,len,i1,i2,p⟩ := ih b (fun x y u v z => w x y (a::u) v (by simp [z])) nd.2 t
    refine ⟨c,_::m,j,.cons g r,by simpa using last,by simp [len],?_,?_,List.pairwise_cons.mpr ⟨?_,p⟩⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,by simp,k,rfl⟩
      obtain ⟨c,d,e⟩ := i1 x h;exact ⟨c,List.mem_cons_of_mem _ d,e⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,by simp,k,rfl⟩
      obtain ⟨x,d,e⟩ := i2 c h;exact ⟨x,List.mem_cons_of_mem _ d,e⟩
    intro x h e
    obtain ⟨c,d,i,rfl⟩ := i1 x h
    have := natRep e
    rw [DD.rep_rot,DD.rep_rot] at this
    exact nd.1 (List.mem_map.mpr ⟨c,d,this.symm⟩)

theorem Road.within {I : Type} {E D : I → I → Prop} {V : I → Prop} {s t : I} {l : List I}
    (r : Road E s t l) (v : ∀ x∈l, V x) (f : ∀ x y, V x → V y → E x y → D x y) : Road D s t l := by
  induction r with
  | one => exact .one _
  | cons e r ih =>
    have u := fun x m => v x (List.mem_cons_of_mem _ m)
    exact .cons (f _ _ (v _ (by simp)) (u _ r.starts) e) (ih u)

theorem Road.final {I : Type} {E : I → I → Prop} {s t : I} {l : List I} (r : Road E s t l) : t∈l := by
  induction r with
  | one => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- From a cyclic list of necklace representatives to a ring of literal words. -/
theorem ringOf {A : DD.Word n → DD.Word n → Prop} {S E : W n → W n → Prop}
    (al : ∀ a b, A a b → ∀ k, ∃ t, S (nat (DD.rot hn a k)) (nat (DD.rot hn b t)))
    (up : ∀ x y, BandW r x → BandW r y → S x y → E x y)
    {l : List (DD.Word n)} (len : 3≤l.length) (sp : DD.Spans hn r l) {a b : DD.Word n}
    (rt : DD.Route A a l b) (close : A b a) : ∃ k, Ring (BandW r) (full hn o) E k := by
  obtain ⟨l',rfl⟩ := rt.cons
  obtain ⟨c,m,j,rd,last,len',i1,i2,p⟩ := literal (o:=o) al a rt.walk sp.1 0
  have cb : c=b := by
    have := (DD.Blocks.routeEnds rt).2
    have q := this.choose_spec
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem this.lt,q] at last
    exact (Option.some.inj last).symm
  subst cb
  have band : ∀ c∈a::l', ∀ i, BandW r (nat (DD.rot hn c i)) := by
    intro c h i
    have g := sp.2.1 c h
    refine ⟨natBin _,?_⟩
    rw [wtNat,BandFlow.wt_eq (hn:=hn) (DD.rep_rot i)]
    exact g
  have v : ∀ x∈m, BandW r x := by
    intro x h;obtain ⟨c,d,i,rfl⟩ := i1 x h;exact band c d i
  obtain ⟨t,g⟩ := al _ _ close j
  refine ⟨t,_,_,m,_,rd.within v up,by simpa [len'] using len,v,p,?_,
    up _ _ (v _ rd.final) (band a (by simp) t) g,?_⟩
  · intro w bw
    obtain ⟨u,rfl⟩ := ofBin bw.1
    have h : DD.band r u := by rw [BandW,wtNat] at bw;exact bw.2
    obtain ⟨c,d,e⟩ := List.mem_map.mp (sp.2.2 u h)
    obtain ⟨x,y,i,rfl⟩ := i2 c d
    obtain ⟨k,_,z⟩ := DD.rep_rel ((DD.rep_rot (hn:=hn) (a:=c) i).trans e)
    exact ⟨_,y,natRot _ _ k z⟩
  intro i
  rw [DD.rot_nil];rfl

theorem bandProper (r1 : 1≤r) (hr : 2*r≤n) (x : W n) (b : BandW r x) : Bin x ∧ ¬Flat x := by
  refine ⟨b.1,fun f => ?_⟩
  have h0 : 0<n := by omega
  have e : x=K (x ⟨0,h0⟩) := funext (fun i => f _ _)
  have w := b.2
  have c := b.1 ⟨0,h0⟩
  rw [e,wtK] at w
  rcases Nat.lt_or_ge (x ⟨0,h0⟩) 1 with l|l
  · rw [show x ⟨0,h0⟩=0 by omega] at w;omega
  rw [show x ⟨0,h0⟩=1 by omega] at w;omega

/-- The band in plain words: digits at most p+q+1, and between r and n-r digits above p. -/
theorem levelIff (w : W n) : Level p q r w ↔ (∀ i, w i≤p+q+1) ∧
    r≤((List.finRange n).filter (fun i => decide (p<w i))).length ∧
    ((List.finRange n).filter (fun i => decide (p<w i))).length≤n-r := by
  have c : wt (side p w)=((List.finRange n).filter (fun i => decide (p<w i))).length := by
    unfold wt side
    induction (List.finRange n) with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases h : w i≤p
      · simp [h,Nat.not_lt.mpr h]
      simp [h,Nat.lt_of_not_le h,Nat.add_comm]
  unfold Level Over BandW
  rw [c]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun i => by unfold side;split <;> omega,h.2⟩⟩

/-- Any binary band cycle (the statement of Conjecture 3) lifts when both digit parts are even. -/
theorem evenBands (hn : 0<n) (o : n%2=1) (r1 : 1≤r) (hr : 2*r≤n) (po : p%2=1) (qo : q%2=1)
    (c : DD.BandCycle hn r) : ∃ a, Ring (Level p q r) (full hn o) Step a := by
  obtain ⟨l,len,sp,a,b,rt,cl⟩ := c
  have al : ∀ a b, DD.OrbAdj hn a b → ∀ k, ∃ t, Step (nat (DD.rot hn a k)) (nat (DD.rot hn b t)) := by
    intro a b e k
    obtain ⟨t,g⟩ := DD.align e k
    exact ⟨t,natStep (hn:=hn) (DD.edgeOfDist g)⟩
  obtain ⟨k,R⟩ := ringOf (o:=o) (r:=r) (E:=fun x y => Step x y ∧ (p=0 → MonoSupport (full hn o) x → Up x y))
    al (fun _ _ _ _ s => ⟨s,fun z => by omega⟩) len sp rt cl
  exact ⟨k,liftRing hn o (.inr ⟨po,plainAll p (by omega)⟩) ⟨qo,plainAll q (by omega)⟩
    (bandProper r1 hr) R⟩

/-- A band cycle with the orientation property lifts for both splittings. -/
theorem allBands (hn : 0<n) (o : n%2=1) (r1 : 1≤r) (hr : 2*r≤n) (po : p=0 ∨ p%2=1) (qo : q%2=1)
    (c : Opus02.FineBand hn r) : ∃ a, Ring (Level p q r) (full hn o) Step a := by
  obtain ⟨l,len,sp,a,b,rt,cl⟩ := c
  have off : ∀ x : W n, BandW r x → ∃ i, x i=0 := by
    intro x bx
    apply byContradiction;intro h
    have e : x=K 1 := funext (fun i => by
      have := bx.1 i;have : x i≠0 := fun z => h ⟨i,z⟩;change x i=1;omega)
    have := bx.2;rw [e,wtK] at this;omega
  have on : ∀ x : W n, BandW r x → ∃ i, x i≠0 := by
    intro x bx
    apply byContradiction;intro h
    have e : x=K 0 := funext (fun i => byContradiction (fun z => h ⟨i,z⟩))
    have := bx.2;rw [e,wtK] at this;omega
  obtain ⟨k,R⟩ := ringOf (o:=o) (r:=r) (S:=Oriented (full hn o))
    (E:=fun x y => Step x y ∧ (p=0 → MonoSupport (full hn o) x → Up x y))
    (fun a b e k => by obtain ⟨t,g⟩ := DD.alignFine e k;exact ⟨t,fineOriented g⟩)
    (fun x y bx by' s => ⟨s.1,fun _ m => s.2 (off x bx) (on y by') m⟩) len sp rt cl
  exact ⟨k,liftRing hn o (po.imp_right (fun h => ⟨h,plainAll p (by omega)⟩)) ⟨qo,plainAll q (by omega)⟩
    (bandProper r1 hr) R⟩

/-- **Two widest bands over every split.** Odd n≥7, digits 0,...,p+q+1, q odd, p zero or odd. -/
theorem widestLevels (hn : 0<n) (o : n%2=1) (n7 : 7≤n) (po : p=0 ∨ p%2=1) (qo : q%2=1) (rr : r=1 ∨ r=2) :
    ∃ a, Ring (Level p q r) (full hn o) Step a := by
  have f := Opus02.fineBands hn n7 o
  rcases rr with rfl|rfl
  · exact allBands hn o (by omega) (by omega) po qo f.1
  exact allBands hn o (by omega) (by omega) po qo f.2

/-- Every alphabet size b≥3 has a threshold t (1 for odd b, 2 for even b) for which both bands of
{words with between r and n-r digits at least t} have unit-step Hamilton cycles on rotation classes. -/
theorem everyAlphabet (hn : 0<n) (o : n%2=1) (n7 : 7≤n) (b : Nat) (b3 : 3≤b) (rr : r=1 ∨ r=2) :
    ∃ p q a, p+q+2=b ∧ p=(if b%2=1 then 0 else 1) ∧
      Ring (Level p q r) (full hn o) Step a := by
  by_cases h : b%2=1
  · obtain ⟨a,R⟩ := widestLevels (p:=0) (q:=b-2) hn o n7 (.inl rfl) (by omega) rr
    exact ⟨0,b-2,a,by omega,by simp [h],R⟩
  obtain ⟨a,R⟩ := widestLevels (p:=1) (q:=b-3) hn o n7 (.inr rfl) (by omega) rr
  exact ⟨1,b-3,a,by omega,by simp [h],R⟩
end
end W1
#print axioms W1.evenBands
#print axioms W1.widestLevels
#print axioms W1.everyAlphabet

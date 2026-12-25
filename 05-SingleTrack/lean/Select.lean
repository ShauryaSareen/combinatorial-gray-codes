import Growth
import Allocation
import Cert5
/-! F1-08. Edge selection inside one Boolean cube of dimension at least five. -/
namespace Select
open DD RowPair LocalCube Growth
open scoped Classical
variable {m n i j r t : Nat} {c : Bool} {I J : List Nat} {x y z u v w a b : W} {A B L : List W}

def pairs (B : List W) : List (W×W) := B.zip B.tail
theorem pairs_cons (x y : W) (B) : pairs (x::y::B)=(x,y)::pairs (y::B) := rfl
theorem mem_pairs : (a,b)∈pairs B ↔ Occurs a b B := by
  induction B with
  | nil => simp [pairs,Occurs]
  | cons x B ih =>
    cases B with
    | nil =>
      simp only [pairs,List.tail_cons,List.zip_nil_right,List.not_mem_nil,false_iff]
      rintro ⟨L,Q,h⟩
      have := congrArg List.length h
      simp at this; omega
    | cons y B =>
      rw [pairs_cons,List.mem_cons,ih]
      constructor
      · rintro (h|⟨L,Q,h⟩)
        · injection h with h g; subst h g; exact ⟨[],B,rfl⟩
        exact ⟨x::L,Q,by rw [h]; rfl⟩
      rintro ⟨L,Q,h⟩
      cases L with
      | nil => simp at h; exact .inl (by rw [h.1,h.2.1])
      | cons q L => simp at h; exact .inr ⟨L,Q,h.2⟩
theorem pairs_nodup (nd : B.Nodup) : (pairs B).Nodup := by
  induction B with
  | nil => simp [pairs]
  | cons x B ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    cases B with
    | nil => simp [pairs]
    | cons y B =>
      rw [pairs_cons]
      exact List.nodup_cons.mpr ⟨fun h => p (occurs_mem (mem_pairs.mp h)).1,ih q⟩
theorem pairs_length : (pairs B).length=B.length-1 := by simp [pairs]

open Allocation in
theorem fresh {β : Type} {Y used : List β} {R : β → Prop} (g : Y.Nodup) (h : used.length<cnt Y R) :
    ∃ y∈Y, R y ∧ y∉used := by
  apply Classical.byContradiction
  intro no
  have : (part Y R).length≤used.length := length_bound (nd g R) (by
    intro y hy
    obtain ⟨p,q⟩ := Allocation.mem.mp hy
    exact Classical.byContradiction fun k => no ⟨y,p,q,k⟩)
  unfold cnt at h
  omega

open Allocation in
theorem greedy {α β : Type} [Nonempty β] {X : List α} {Y used : List β} {R : α → β → Prop} (d : X.Nodup)
    (g : Y.Nodup) (h : ∀ x∈X, used.length+X.length≤cnt Y (R x)) :
    ∃ f : α → β, (∀ x∈X, f x∈Y ∧ R x (f x) ∧ f x∉used) ∧ ∀ x∈X, ∀ y∈X, f x=f y → x=y := by
  induction X generalizing used with
  | nil =>
    exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp⟩
  | cons x X ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp d
    obtain ⟨y,hy,ry,nu⟩ := fresh (used:=used) (R:=R x) g (by
      have := h x (by simp); simp only [List.length_cons] at this; omega)
    obtain ⟨f,f1,f2⟩ := ih (used:=y::used) q (by
      intro z hz; have := h z (by simp [hz]); simp only [List.length_cons] at this ⊢; omega)
    have ne : ∀ z∈X, z≠x := fun z hz e => p (e ▸ hz)
    refine ⟨fun z => if z=x then y else f z,?_,?_⟩
    · intro z hz
      by_cases e : z=x
      · subst e; simp [hy,ry,nu]
      have hz' := (List.mem_cons.mp hz).resolve_left e
      have := f1 z hz'
      simp only [if_neg e]
      exact ⟨this.1,this.2.1,fun k => this.2.2 (List.mem_cons_of_mem _ k)⟩
    intro z hz w hw
    have aux : ∀ z∈X, f z≠y := fun z hz e => (f1 z hz).2.2 (by simp [e])
    by_cases e : z=x <;> by_cases k : w=x
    · intro _; rw [e,k]
    · simp only [if_pos e,if_neg k]
      exact fun h => False.elim (aux w ((List.mem_cons.mp hw).resolve_left k) h.symm)
    · simp only [if_neg e,if_pos k]
      exact fun h => False.elim (aux z ((List.mem_cons.mp hz).resolve_left e) h)
    simp only [if_neg e,if_neg k]
    exact f2 z ((List.mem_cons.mp hz).resolve_left e) w ((List.mem_cons.mp hw).resolve_left k)

/-- the 2^|I| points of a cube -/
def points : List Nat → W → List W
  | [],x => [x]
  | i::I,x => points I x ++ points I (change i x)
theorem points_length (I x) : (points I x).length=2^I.length := by
  induction I generalizing x with
  | nil => rfl
  | cons i I ih => simp only [points,List.length_append,ih,List.length_cons,Nat.pow_succ]; omega
theorem points_face (h : w∈points I x) : Face I x w := by
  induction I generalizing x with
  | nil => simp [points] at h; subst h; exact fun _ _ => rfl
  | cons i I ih =>
    intro k hk
    have ki : k≠i := fun e => hk (by simp [e])
    have kI : k∉I := fun e => hk (by simp [e])
    rcases List.mem_append.mp h with h|h
    · exact ih h k kI
    rw [ih h k kI]; simp [change,ki]
theorem points_nodup (nd : I.Nodup) (x) : (points I x).Nodup := by
  induction I generalizing x with
  | nil => simp [points]
  | cons i I ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨ih q _,ih q _,?_⟩
    rintro a ha b hb rfl
    have h := points_face ha i p
    rw [points_face hb i p] at h
    simp [change] at h

open Allocation in
theorem face_vertices (s : Segment n I x y B) (nd : I.Nodup) (hr : r∈I) (c : Bool) :
    2^(I.length-1)≤cnt B (fun w => w r=c) := by
  let x' : W := if x r=c then x else change r x
  have e : x' r=c := by
    unfold x'; split
    · assumption
    rename_i h; simp only [change,if_true]; revert h; cases x r <;> cases c <;> simp
  have f : Face I x x' := by
    intro k hk
    have : k≠r := fun h => hk (h ▸ hr)
    unfold x'; split
    · rfl
    simp [change,this]
  have h := length_bound (B:=part B (fun w => w r=c)) (points_nodup (nd.erase r) x') (by
    intro w hw
    have g := points_face hw
    refine Allocation.mem.mpr ⟨(s.2.2 w).mpr ?_,(g r nd.not_mem_erase).trans e⟩
    exact combine f fun k hk => g k fun l => hk (List.mem_of_mem_erase l))
  rwa [points_length,List.length_erase_of_mem hr] at h

theorem segment_length (s : Segment n I x y B) (nd : I.Nodup) : 2^I.length≤B.length := by
  rw [←points_length I x]
  exact length_bound (points_nodup nd x) fun w hw => (s.2.2 w).mpr (points_face hw)

/-- An edge leaving the plane x_r=c flips r. -/
theorem crossing (px : Edge x y n) (rn : r<n) (h : x r≠y r) : EqP y (change r x) n := by
  obtain ⟨k,_,_,eq⟩ := px
  have : r=k := Classical.byContradiction fun e => h (eq r rn e)
  subst this
  intro i il
  by_cases e : i=r
  · subst e; simp only [change,if_true]; revert h; cases x i <;> cases y i <;> simp
  simp only [change,if_neg e]; exact (eq i il e).symm

open Allocation in
theorem runs (t : Trail n x B y) (nd : B.Pairwise (fun a b => ¬EqP a b n)) (rn : r<n) (c : Bool) :
    let ins := cnt (pairs B) (fun e => e.1 r=c ∧ e.2 r=c)
    let vc := cnt B (fun w => w r=c)
    vc≤2*ins+2 ∧ (x r≠c → vc≤2*ins+1) ∧
      ∀ z T, B=x::z::T → x r=c → z r=c → vc≤2*ins+1 := by
  induction t with
  | single x =>
    simp only [pairs,List.tail_cons,List.zip_nil_right,Allocation.nil,Allocation.cons]
    refine ⟨by split <;> omega,fun h => by simp [h],?_⟩
    intro z T h; simp at h
  | @step x y z T e t ih =>
    obtain ⟨S,rfl⟩ := trail_form t
    obtain ⟨p,q⟩ := List.pairwise_cons.mp nd
    obtain ⟨i1,i2,i3⟩ := ih q
    simp only [pairs_cons,Allocation.cons] at i1 i2 i3 ⊢
    by_cases hx : x r=c <;> by_cases hy : y r=c
    · simp only [hx,hy,and_self,if_true] at i1 i2 i3 ⊢
      refine ⟨by omega,fun h => absurd rfl h,fun _ _ _ _ _ => by omega⟩
    · have := i2 hy
      simp only [hx,hy,and_false,if_true,if_false] at this i1 i2 i3 ⊢
      refine ⟨by omega,fun h => absurd rfl h,?_⟩
      intro z T h _ hz
      simp at h
      rw [h.1] at hy; exact absurd hz hy
    · cases S with
      | nil =>
        simp [pairs,Allocation.nil,hx,hy]
      | cons w S =>
        have hw : w r=c := by
          cases t with
          | step f s =>
            obtain ⟨_,g⟩ := trail_form s
            injection g with g _; subst g
            apply Classical.byContradiction; intro hw
            apply p w (by simp)
            have a1 := crossing e rn (fun h => hx (h.trans hy))
            have a2 := crossing f rn (fun h => hw (h.symm.trans hy))
            intro k kl
            rw [a2 k kl]
            have := a1 k kl
            simp only [change] at this ⊢
            split
            · rename_i h; subst h; simp at this; simp [this]
            rename_i h; simp only [if_neg h] at this; exact this.symm
        have := i3 w S rfl hy hw
        simp only [hx,hy,false_and,if_true,if_false] at this i1 ⊢
        exact ⟨by omega,fun _ => by omega,fun _ _ _ h => absurd h (by simp)⟩
    · have := i2 hy
      simp only [hx,hy,and_false,if_false] at this i1 ⊢
      exact ⟨by omega,fun _ => by omega,fun _ _ _ h => absurd h (by simp)⟩

theorem segment_apart (s : Segment n I x y B) (bd : ∀ i∈I, i<n) :
    B.Pairwise (fun a b => ¬EqP a b n) := by
  apply s.2.1.imp_of_mem
  intro a b ha hb ne e
  apply ne; funext k
  by_cases h : k∈I
  · exact e k (bd k h)
  rw [(s.2.2 a).mp ha k h,(s.2.2 b).mp hb k h]

open Allocation in
theorem face_edges (s : Segment n I x y B) (nd : I.Nodup) (bd : ∀ i∈I, i<n) (hr : r∈I) (c : Bool) :
    2^(I.length-1)≤2*cnt (pairs B) (fun e => e.1 r=c ∧ e.2 r=c)+2 :=
  Nat.le_trans (face_vertices s nd hr c) (runs s.1 (segment_apart s bd) (bd r hr) c).1

/-- What the selection returns. Each face (r,c) gets its own path edge avoiding `bad`;
    K more path edges are reserved. -/
def Chosen (n : Nat) (I : List Nat) (bad : Nat×Bool → W×W → Prop) (K : Nat) (x y : W) : Prop :=
  ∃ (B : List W) (φ : Nat×Bool → W×W) (ψ : Nat → W×W), Segment n I x y B ∧
    (∀ r∈I, ∀ c, Occurs (φ (r,c)).1 (φ (r,c)).2 B ∧ (φ (r,c)).1 r=c ∧ (φ (r,c)).2 r=c ∧
      ¬bad (r,c) (φ (r,c))) ∧
    (∀ r∈I, ∀ c, ∀ s∈I, ∀ d, φ (r,c)=φ (s,d) → r=s ∧ c=d) ∧
    (∀ k<K, Occurs (ψ k).1 (ψ k).2 B ∧ ∀ r∈I, ∀ c, ψ k≠φ (r,c)) ∧
    ∀ k<K, ∀ l<K, ψ k=ψ l → k=l

def Rare (bad : Nat×Bool → W×W → Prop) : Prop :=
  ∀ δ e f, bad δ e → bad δ f → e=f ∨ e=(f.2,f.1)

def demands (I : List Nat) : List (Nat×Bool) := I.flatMap fun r => [(r,false),(r,true)]
theorem mem_demands {δ : Nat×Bool} : δ∈demands I ↔ δ.1∈I := by
  obtain ⟨r,c⟩ := δ
  simp only [demands,List.mem_flatMap]
  constructor
  · rintro ⟨s,hs,h⟩; simp at h; rcases h with h|h <;> (rw [h.1]; exact hs)
  exact fun h => ⟨r,h,by cases c <;> simp⟩
theorem demands_length (I) : (demands I).length=2*I.length := by
  induction I with
  | nil => rfl
  | cons r I ih =>
    rw [show demands (r::I)=(r,false)::(r,true)::demands I from rfl]
    simp only [List.length_cons,ih]; omega
theorem demands_nodup (nd : I.Nodup) : (demands I).Nodup := by
  induction I with
  | nil => simp [demands]
  | cons r I ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    rw [show demands (r::I)=(r,false)::(r,true)::demands I from rfl]
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => p (mem_demands.mp h),ih q⟩⟩
    intro h
    rcases List.mem_cons.mp h with h|h
    · simp at h
    exact p (mem_demands.mp h)

open Allocation in
theorem all_count {α : Type} (Y : List α) : cnt Y (fun _ => True)=Y.length := allCount _ _ (by simp)

/-- add the K spare edges -/
theorem with_spares {bad : Nat×Bool → W×W → Prop} (s : Segment n I x y B) (nd : I.Nodup) {K : Nat}
    (room : 2*I.length+K+1≤2^I.length) {φ : Nat×Bool → W×W}
    (h1 : ∀ r∈I, ∀ c, Occurs (φ (r,c)).1 (φ (r,c)).2 B ∧ (φ (r,c)).1 r=c ∧ (φ (r,c)).2 r=c ∧
      ¬bad (r,c) (φ (r,c)))
    (h2 : ∀ r∈I, ∀ c, ∀ s∈I, ∀ d, φ (r,c)=φ (s,d) → r=s ∧ c=d) : Chosen n I bad K x y := by
  obtain ⟨ψ,p,q⟩ := greedy (X:=List.range K) (Y:=pairs B) (used:=(demands I).map φ)
    (R:=fun _ _ => True) List.nodup_range (pairs_nodup s.2.1) (by
      intro k _
      rw [all_count,pairs_length,List.length_map,demands_length,List.length_range]
      have := segment_length s nd
      omega)
  refine ⟨B,φ,ψ,s,h1,h2,?_,fun k hk l hl => q k (by simpa using hk) l (by simpa using hl)⟩
  intro k hk
  obtain ⟨a,_,b⟩ := p k (by simpa using hk)
  exact ⟨mem_pairs.mp a,fun r hr c e => b (List.mem_map.mpr ⟨(r,c),mem_demands.mpr hr,e.symm⟩)⟩

theorem growth : ∀ t, 6≤t → 4*t+6≤2^(t-1) := by
  intro t h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih =>
    have := ih (by omega)
    rw [show 6+(k+1)-1=6+k-1+1 by omega,Nat.pow_succ]; omega

open Allocation in
theorem bad_count {bad : Nat×Bool → W×W → Prop} (ra : Rare bad) (nd : B.Nodup) (δ) :
    cnt (pairs B) (bad δ)≤1 := by
  apply Classical.byContradiction; intro h
  obtain ⟨e,he,be,_⟩ := fresh (used:=[]) (R:=bad δ) (pairs_nodup nd) (show ([]:List (W×W)).length<_ by simp; omega)
  obtain ⟨f,hf,bf,ne⟩ := fresh (used:=[e]) (R:=bad δ) (pairs_nodup nd) (show ([e]:List (W×W)).length<_ by simp; omega)
  rcases ra δ f e bf be with h|h
  · exact ne (by simp [h])
  exact occurs_flip nd (mem_pairs.mp he) (mem_pairs.mp (h ▸ hf))

open Allocation in
theorem select_large {bad : Nat×Bool → W×W → Prop} (nd : I.Nodup) (bd : ∀ i∈I, i<n)
    (big : 6≤I.length) (hj : j∈I) (ra : Rare bad) {K : Nat} (room : 2*I.length+K+1≤2^I.length) (x : W) :
    Chosen n I bad K x (change j x) := by
  obtain ⟨B,s⟩ := lace I x (change j x) nd bd (by
    intro k hk; have : k≠j := fun e => hk (e ▸ hj)
    simp [change,this]) (flip_parity (LocalCube.flip (bd j hj) x))
  obtain ⟨φ,p,q⟩ := greedy (X:=demands I) (Y:=pairs B) (used:=[])
    (R:=fun δ e => (e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2) ∧ ¬bad δ e) (demands_nodup nd) (pairs_nodup s.2.1) (by
      intro δ hδ
      have a := face_edges s nd bd (mem_demands.mp hδ) δ.2
      have b := bad_count ra s.2.1 δ
      have g := growth _ big
      have c := union (pairs B) (bad δ) (fun e => (e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2) ∧ ¬bad δ e)
      have d := mono (pairs B) (fun e => e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2)
        (fun e => bad δ e ∨ (e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2) ∧ ¬bad δ e) (by
          intro e _ h; by_cases k : bad δ e
          · exact .inl k
          exact .inr ⟨h,k⟩)
      have f : cnt (part (pairs B) (fun e => ¬bad δ e)) (fun e => (e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2) ∧ ¬bad δ e)
          ≤cnt (pairs B) (fun e => (e.1 δ.1=δ.2 ∧ e.2 δ.1=δ.2) ∧ ¬bad δ e) := by
        rw [both]; exact mono _ _ _ fun _ _ h => h.2
      rw [demands_length]
      simp only [List.length_nil]
      omega)
  refine with_spares s nd room (φ:=φ) ?_ ?_
  · intro r hr c
    obtain ⟨a,⟨b1,b2⟩,b⟩ := p (r,c) (mem_demands.mpr hr)
    exact ⟨mem_pairs.mp a,b1.1,b1.2,b2⟩
  intro r hr c s hs d e
  have := q (r,c) (mem_demands.mpr hr) (s,d) (mem_demands.mpr hs) e
  injection this with a b; exact ⟨a,b⟩

/-- the point with coordinate code k relative to x -/
def spot (g : Nat → Nat) (x : W) (k : Nat) : W := fun q =>
  if q=g 0 then x q ^^ k.testBit 0 else if q=g 1 then x q ^^ k.testBit 1 else
  if q=g 2 then x q ^^ k.testBit 2 else if q=g 3 then x q ^^ k.testBit 3 else
  if q=g 4 then x q ^^ k.testBit 4 else x q
def Inj5 (g : Nat → Nat) : Prop := ∀ a<5, ∀ b<5, g a=g b → a=b

theorem spot_at {g} (h : Inj5 g) (x k) {a : Nat} (l : a<5) : spot g x k (g a)=(x (g a) ^^ k.testBit a) := by
  have n (b) (bl : b<5) (e : a≠b) : g a≠g b := fun f => e (h a l b bl f)
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [spot,n]
theorem spot_off {g x k q} (h : ∀ a<5, q≠g a) : spot g x k q=x q := by
  simp [spot,h]

theorem five (P : Nat → Prop) (h : ∀ a<5, P a) : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega)⟩

theorem spot_edge {g} (h : Inj5 g) (gn : ∀ a<5, g a<n) (x) {k l : Nat}
    (e : ∃ a<5, k.testBit a≠l.testBit a ∧ ∀ b<5, b≠a → k.testBit b=l.testBit b) :
    Edge (spot g x k) (spot g x l) n := by
  obtain ⟨a,al,ne,eq⟩ := e
  refine ⟨g a,gn a al,?_,?_⟩
  · rw [spot_at h _ _ al,spot_at h _ _ al]
    revert ne; cases x (g a) <;> cases k.testBit a <;> cases l.testBit a <;> decide
  intro q _ qa
  by_cases c : ∃ b<5, q=g b
  · obtain ⟨b,bl,rfl⟩ := c
    rw [spot_at h _ _ bl,spot_at h _ _ bl,eq b bl (fun e => qa (by rw [e]))]
  rw [spot_off fun a al e => c ⟨a,al,e⟩,spot_off fun a al e => c ⟨a,al,e⟩]

theorem trail_codes {g} (h : Inj5 g) (gn : ∀ a<5, g a<n) (x) (k : Nat) (T : List Nat)
    (s : ∀ e∈(k::T).zip T, ∃ a<5, e.1.testBit a≠e.2.testBit a ∧ ∀ b<5, b≠a → e.1.testBit b=e.2.testBit b) :
    Trail n (spot g x k) ((k::T).map (spot g x)) (spot g x ((k::T).getLast (by simp))) := by
  induction T generalizing k with
  | nil => exact .single _
  | cons l T ih =>
    refine .step (spot_edge h gn x (s (k,l) (by simp))) ?_
    have := ih l (fun e he => s e (by simp only [List.zip_cons_cons,List.mem_cons]; exact .inr he))
    simpa using this

theorem spot_inj {g} (h : Inj5 g) {x k l} (kl : k<32) (ll : l<32) (e : spot g x k=spot g x l) : k=l := by
  apply code_inj5 k kl l ll
  intro a al
  have := congrFun e (g a)
  rw [spot_at h _ _ al,spot_at h _ _ al] at this
  revert this; cases x (g a) <;> cases k.testBit a <;> cases l.testBit a <;> decide

/-- Dimension five, coordinates g 0,...,g 4, endpoints differing at g 0. -/
theorem select_five' {g : Nat → Nat} {bad : Nat×Bool → W×W → Prop} (h : Inj5 g) (gn : ∀ a<5, g a<n)
    (gI : ∀ q, q∈I ↔ ∃ a<5, q=g a) (nd : I.Nodup) (ra : Rare bad) {K : Nat}
    (room : 2*I.length+K+1≤2^I.length) (x : W) : Chosen n I bad K x (change (g 0) x) := by
  have z0 : spot g x 0=x := by
    funext q
    by_cases c : ∃ b<5, q=g b
    · obtain ⟨b,bl,rfl⟩ := c; rw [spot_at h _ _ bl]; simp
    exact spot_off fun a al e => c ⟨a,al,e⟩
  have z1 : spot g x 1=change (g 0) x := by
    funext q
    by_cases c : ∃ b<5, q=g b
    · obtain ⟨b,bl,rfl⟩ := c; rw [spot_at h _ _ bl]
      by_cases b0 : b=0
      · subst b0; simp [change]
      have : g b≠g 0 := fun e => b0 (h b bl 0 (by omega) e)
      have t : ∀ b<5, b≠0 → Nat.testBit 1 b=false := by decide
      simp [change,this,t b bl b0]
    rw [spot_off fun a al e => c ⟨a,al,e⟩]
    simp [change,show q≠g 0 from fun e => c ⟨0,by omega,e⟩]
  have tr : Trail n x (tour5.map (spot g x)) (change (g 0) x) := by
    have := trail_codes (n:=n) h gn x 0 tour5.tail steps5
    change Trail n (spot g x 0) (tour5.map (spot g x)) (spot g x 1) at this
    rwa [z0,z1] at this
  have seg : Segment n I x (change (g 0) x) (tour5.map (spot g x)) := by
    refine ⟨tr,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact nodup5.imp_of_mem fun ha hb ne e => ne (spot_inj h (lt5 _ ha) (lt5 _ hb) e)
    intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨k,_,rfl⟩ q hq
      exact spot_off fun a al e => hq ((gI q).mpr ⟨a,al,e⟩)
    intro f
    obtain ⟨k,kl,e0,e1,e2,e3,e4⟩ := code_of (x (g 0) ^^ w (g 0)) (x (g 1) ^^ w (g 1))
      (x (g 2) ^^ w (g 2)) (x (g 3) ^^ w (g 3)) (x (g 4) ^^ w (g 4))
    refine ⟨k,all5 k kl,?_⟩
    funext q
    by_cases c : ∃ b<5, q=g b
    · obtain ⟨b,bl,rfl⟩ := c; rw [spot_at h _ _ bl]
      have : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [e0,e1,e2,e3,e4,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    rw [spot_off fun a al e => c ⟨a,al,e⟩]
    exact (f q fun hq => c ((gI q).mp hq)).symm
  let E : Nat → W×W := fun i => (spot g x (vert i),spot g x (vert (i+1)))
  have occ (i) (il : i<31) : Occurs (E i).1 (E i).2 (tour5.map (spot g x)) := by
    exact ⟨(tour5.take i).map (spot g x),(tour5.drop (i+2)).map (spot g x),by
      conv => lhs; rw [occurs5 i il]
      rw [List.map_append]; rfl⟩
  have Einj (i) (il : i<31) (j) (jl : j<31) (e : E i=E j) : i=j :=
    vert_inj i (by omega) j (by omega) (spot_inj h (vert_lt i (by omega)) (vert_lt j (by omega))
      (congrArg Prod.fst e))
  let ix : Nat → Nat := fun q => if q=g 0 then 0 else if q=g 1 then 1 else if q=g 2 then 2 else if q=g 3 then 3 else 4
  have ixg (a) (al : a<5) : ix (g a)=a := by
    have n (b) (bl : b<5) (e : a≠b) : g a≠g b := fun f => e (h a al b bl f)
    have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [ix,n]
  -- faces are relative to x: a coordinate value c corresponds to the code bit x_r ^^ c
  let pos : Nat×Bool → Nat → Nat := fun δ k => place5 (ix δ.1) (x δ.1 ^^ δ.2) k
  let φ : Nat×Bool → W×W := fun δ => if bad δ (E (pos δ 0)) then E (pos δ 1) else E (pos δ 0)
  have form (δ) : ∃ k<2, φ δ=E (pos δ k) ∧ (∀ a<5, δ.1=g a → ¬bad δ (E (pos δ k))) := by
    by_cases b : bad δ (E (pos δ 0))
    · refine ⟨1,by omega,if_pos b,?_⟩
      intro a al e b'
      have p0 := (place_ok a al (x δ.1 ^^ δ.2) 0 (by omega)).1
      have p1 := (place_ok a al (x δ.1 ^^ δ.2) 1 (by omega)).1
      have q0 : pos δ 0=place5 a (x δ.1 ^^ δ.2) 0 := by simp only [pos]; rw [e,ixg a al]
      have q1 : pos δ 1=place5 a (x δ.1 ^^ δ.2) 1 := by simp only [pos]; rw [e,ixg a al]
      rcases ra δ _ _ b b' with f|f
      · have := Einj _ (q0 ▸ p0) _ (q1 ▸ p1) f
        rw [q0,q1] at this
        have := (place_inj a al _ 0 (by omega) a al _ 1 (by omega) this).2.2
        omega
      have o0 := occ _ (q0 ▸ p0)
      rw [f] at o0
      exact occurs_flip seg.2.1 (occ _ (q1 ▸ p1)) o0
    exact ⟨0,by omega,if_neg b,fun _ _ _ => b⟩
  refine with_spares seg nd room (φ:=φ) ?_ ?_
  · intro r hr c
    obtain ⟨a,al,rfl⟩ := (gI r).mp hr
    obtain ⟨k,kl,e,nb⟩ := form (g a,c)
    rw [e]
    have q : pos (g a,c) k=place5 a (x (g a) ^^ c) k := by simp only [pos]; rw [ixg a al]
    obtain ⟨p,b1,b2⟩ := place_ok a al (x (g a) ^^ c) k kl
    refine ⟨occ _ (q ▸ p),?_,?_,nb a al rfl⟩ <;> simp only [E,q] <;> rw [spot_at h _ _ al] <;>
      simp only [b1,b2,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  intro r hr c s hs d e
  obtain ⟨a,al,rfl⟩ := (gI r).mp hr
  obtain ⟨b,bl,rfl⟩ := (gI s).mp hs
  obtain ⟨k,kl,e1,_⟩ := form (g a,c)
  obtain ⟨l,ll,e2,_⟩ := form (g b,d)
  rw [e1,e2] at e
  have q : pos (g a,c) k=place5 a (x (g a) ^^ c) k := by simp only [pos]; rw [ixg a al]
  have q' : pos (g b,d) l=place5 b (x (g b) ^^ d) l := by simp only [pos]; rw [ixg b bl]
  have := Einj _ (q ▸ (place_ok a al _ k kl).1) _ (q' ▸ (place_ok b bl _ l ll).1) e
  rw [q,q'] at this
  obtain ⟨ab,cd,_⟩ := place_inj a al _ k kl b bl _ l ll this
  subst ab
  refine ⟨rfl,?_⟩
  revert cd; cases x (g a) <;> cases c <;> cases d <;> decide

theorem select {bad : Nat×Bool → W×W → Prop} (nd : I.Nodup) (bd : ∀ i∈I, i<n)
    (big : 5≤I.length) (hj : j∈I) (ra : Rare bad) {K : Nat} (room : 2*I.length+K+1≤2^I.length) (x : W) :
    Chosen n I bad K x (change j x) := by
  by_cases l : 6≤I.length
  · exact select_large nd bd l hj ra room x
  have l5 : I.length=5 := by omega
  let J := j::I.erase j
  have jl : J.length=5 := by simp only [J,List.length_cons,List.length_erase_of_mem hj]; omega
  have jn : J.Nodup := List.nodup_cons.mpr ⟨nd.not_mem_erase,nd.erase _⟩
  have mem (q) : q∈J ↔ q∈I := by
    by_cases e : q=j
    · simp [J,e,hj]
    simp [J,e,List.mem_erase_of_ne e]
  let g : Nat → Nat := fun a => J.getD a 0
  have ga (a) (al : a<5) : g a=J[a]'(by rw [jl]; exact al) := by simp [g,List.getD,List.getElem?_eq_getElem (show a<J.length by omega)]
  have gI (q) : q∈I ↔ ∃ a<5, q=g a := by
    rw [←mem,List.mem_iff_getElem]
    constructor
    · rintro ⟨a,al,e⟩; exact ⟨a,by omega,by rw [ga a (by omega),e]⟩
    rintro ⟨a,al,e⟩; exact ⟨a,by omega,by rw [e,ga a al]⟩
  have inj : Inj5 g := by
    intro a al b bl e
    rw [ga a al,ga b bl] at e
    have pw := List.pairwise_iff_getElem.mp jn
    rcases Nat.lt_trichotomy a b with l|l|l
    · exact absurd e (pw a b (by omega) (by omega) l)
    · exact l
    exact absurd e.symm (pw b a (by omega) (by omega) l)
  exact select_five' (g:=g) inj (fun a al => bd _ ((gI _).mpr ⟨a,al,rfl⟩)) gI nd ra room x
end Select
#print axioms Select.select

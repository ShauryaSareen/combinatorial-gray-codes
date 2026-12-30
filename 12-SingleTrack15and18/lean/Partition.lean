import Shape
import Core
import ProjGroups

/-! Counting complete classes of head positions in two different quotients.
One distinguished layer per class counts the orbits without repetitions.
The unpaired part is a union of triples and has even size. -/
namespace Ex.Code
open Net Multiplier
set_option maxHeartbeats 500000

def bottom (s : Nat → Bool) (l : Nat → Nat) (i : Nat) : Nat :=
  if s i ∧ l i=0 then 1 else 0

theorem layers {n d : Nat} (s : Nat → Bool) (l c : Nat → Nat)
    (hd : 0<d)
    (lt : ∀ i, i<n → l i<d)
    (inj : ∀ i j, i<n → j<n → c i=c j → l i=l j → i=j)
    (full : ∀ i, i<n → s i → ∀ y, y<d → ∃ j, j<n ∧ s j ∧ c j=c i ∧ l j=y) :
    sum (fun i => (s i).toNat) n = sum (bottom s l) n * d := by
  let g := fun y i => if s i ∧ l i=y then 1 else 0
  have matchCount (x y) (hx : x<d) (hy : y<d) : sum (g x) n=sum (g y) n := by
    let u := fun x y i j => if (s i ∧ l i=x) ∧ (s j ∧ l j=y) ∧ c j=c i then 1 else 0
    have row (x y) (hy : y<d) (i) (hi : i<n) : sum (u x y i) n=g x i := by
      by_cases e : s i ∧ l i=x
      · obtain ⟨j,hj,z,w,v⟩ := full i hi e.1 y hy
        rw [show g x i=1 by simp [g,e]]
        apply Net.one hj (by simp [u,e,z,w,v])
        · intro k _;dsimp only [u];split <;> decide
        · intro k hk b
          simp [u,e] at b
          exact inj _ _ hk hj (b.2.2.trans w.symm) (b.2.1.trans v.symm)
      · rw [show g x i=n*0 by simp [g,e]]
        apply total
        intro j _; simp [u,e]
    have col (j) (hj : j<n) : sum (fun i => u x y i j) n=g y j := by
      rw [←row y x hx j hj]
      apply Proj.sums_eq
      intro i _
      dsimp only [u]
      have e : ((s i ∧ l i=x) ∧ (s j ∧ l j=y) ∧ c j=c i) ↔
          ((s j ∧ l j=y) ∧ (s i ∧ l i=x) ∧ c i=c j) :=
        ⟨fun t => ⟨t.2.1,t.1,t.2.2.symm⟩,fun t => ⟨t.2.1,t.1,t.2.2.symm⟩⟩
      simp only [e]
    rw [←Proj.sums_eq (row x y hy),swap (u x y),Proj.sums_eq col]
  have onePerIndex (i) (hi : i<n) : sum (fun y => g y i) d=(s i).toNat := by
    cases e : s i with
    | false => rw [show Bool.toNat false=d*0 by simp];apply total;intros;simp [g,e]
    | true =>
      apply Net.one (lt i hi) (by simp [g,e])
      · intro y _;dsimp only [g];split <;> decide
      · intro y _ q;simp [g,e] at q;exact q.symm
  rw [←Proj.sums_eq onePerIndex,←swap g,total (fun y hy => matchCount y 0 hy hd),Nat.mul_comm]
  rfl

theorem twoLow {f : Nat → Nat} (le : sum f 18 ≤ 2) :
    ∃ i j, ∀ k, k<18 → f k=1 → k=i ∨ k=j := by
  by_cases z : ∃ i, i<18 ∧ f i=1
  · obtain ⟨i,hi,fi⟩ := z
    by_cases z' : ∃ j, j<18 ∧ f j=1 ∧ j≠i
    · obtain ⟨j,hj,fj,ne⟩ := z'
      refine ⟨i,j,fun k hk fk => ?_⟩
      by_cases a : k=i
      · exact .inl a
      by_cases b : k=j
      · exact .inr b
      let g := fun i j : Nat => if i=j then 1 else 0
      have v (u) (hu : u<18) : sum (g u) 18 = 1 := by
        apply Net.one hu (by simp [g])
        · intro l _;dsimp [g];split <;> decide
        · intro l _;simp [g];exact Eq.symm
      have w : sum (fun r => g i r+g j r+g k r) 18 ≤ sum f 18 := by
        apply Proj.sums_mono
        intro r _
        by_cases x : r=i
        · simp [x,g,ne,a,fi]
        by_cases y : r=j
        · simp [y,g,Ne.symm ne,b,fj]
        by_cases z : r=k
        · simp [z,g,Ne.symm a,Ne.symm b,fk]
        simp [g,Ne.symm x,Ne.symm y,Ne.symm z]
      rw [Net.add,Net.add,v _ hi,v _ hj,v _ hk] at w
      omega
    · exact ⟨i,i,fun k hk fk => .inl (Classical.byContradiction (fun q => z' ⟨k,hk,fk,q⟩))⟩
  · exact ⟨0,0,fun k hk fk => False.elim (z ⟨k,hk,fk⟩)⟩

theorem lift_mod {m q : Nat} (hq : q∣m) {x y : Nat} (e : x%m=y%m) : x%q=y%q := by
  rw [←Nat.mod_mod_of_dvd x hq,e,Nat.mod_mod_of_dvd y hq]

theorem layer_unique {m q : Nat} (hq : q∣m) {x y : Nat} (e : x%q=y%q)
    (g : x%m/q=y%m/q) : x%m=y%m := by
  have a := Nat.mod_add_div (x%m) q
  rw [Nat.mod_mod_of_dvd x hq,e,g,←Nat.mod_mod_of_dvd y hq,Nat.mod_add_div] at a
  exact a.symm

theorem pair_arith {m x y : Nat} (hm : m=262116 ∨ m=131058)
    (e : (x+m/2)%m=y%m) :
    (y+m/2)%m=x%m ∧ x%(m/2)=y%(m/2) ∧ x%m/(m/2) ≠ y%m/(m/2) := by
  have a := lift_mod (q:=m/2) (by rcases hm with rfl|rfl <;> decide) e
  rw [Nat.add_mod_right] at a
  refine ⟨?_,a,?_⟩
  · rw [←Nat.mod_add_mod,←e,Nat.mod_add_mod, Nat.add_assoc,
        show m/2+m/2=m by omega,Nat.add_mod_right]
  · intro g
    have z := layer_unique (m:=m) (q:=m/2) (by rcases hm with rfl|rfl <;> decide) a g
    rw [←z] at e
    rcases hm with rfl|rfl <;> omega

theorem step_arith {m x y : Nat} (hm : m=262116 ∨ m=131058)
    (e : (x+87372)%m=y%m ∨ (x+174744)%m=y%m) :
    x%(m/3)=y%(m/3) ∧ x%m≠y%m := by
  rcases hm with rfl|rfl <;> omega

theorem tri_arith {m x y z : Nat} (hm : m=262116 ∨ m=131058)
    (e : (x+87372)%m=y%m) (f : (x+174744)%m=z%m) :
    y%m≠z%m := by
  rcases hm with rfl|rfl <;> omega

theorem layer_cap {n d : Nat} (l c : Nat → Nat) (lt : ∀ i, i<n → l i<d)
    (inj : ∀ i j, i<n → j<n → c i=c j → l i=l j → i=j)
    (i : Nat) : sum (fun j => (decide (c j=c i)).toNat) n ≤ d := by
  rw [←Nat.mul_one (sum _ _)]
  apply Proj.box (fun j => decide (c j=c i)) (fun j _ => l j) (fun j hj _ _ => lt j hj)
  intro j hj x t ht k hk z u hu e
  exact ⟨inj j k hj hk ((of_decide_eq_true x).trans (of_decide_eq_true z).symm) e,by omega⟩


variable (C : Code)

theorem matchPos {m x y : Nat} (hm : m=262116 ∨ m=131058)
    (p : Per C.b m) (e : (x+87372)%m=y%m) (t : Nat) :
    C.b (t+87372+x)=C.b (t+y) := by
  rw [←modPer p (t+87372+x),←modPer p (t+y)]
  congr 1
  rcases hm with rfl|rfl <;> omega

theorem matchNeg {m x y : Nat} (hm : m=262116 ∨ m=131058)
    (p : Per C.b m) (e : (x+174744)%m=y%m) (t : Nat) :
    C.b (t+x)=C.b (t+87372+y) := by
  rw [←modPer p (t+x),←modPer p (t+87372+y)]
  congr 1
  rcases hm with rfl|rfl <;> omega

theorem stableClasses {m h : Nat} (hm : m=262116 ∨ m=131058)
    (tri : ∀ i, i<18 → ¬ C.mate m h i → C.mate m 87372 i ∧ C.mate m 174744 i)
    (stable : ∀ i j, i<18 → j<18 → ¬ C.mate m h i →
      C.a i%(m/3)=C.a j%(m/3) → ¬ C.mate m h j)
    (lift : m=262116 ∨ Per C.b 131058 ∨
      (∀ i, i<18 → ¬ C.mate m h i → C.mate 262116 87372 i ∧ C.mate 262116 174744 i))
    (t i j : Nat) (hi : i<18) (hj : j<18)
    (x : C.b (t+C.a i)=true) (y : C.b (t+87372+C.a j)=true) :
    (¬ C.mate m h i → ¬ C.mate m h j ∧ C.a i%(m/3)=C.a j%(m/3)) ∧
    (¬ C.mate m h j → ¬ C.mate m h i) := by
  have q : ∃ r, (r=262116 ∨ r=131058) ∧ m∣r ∧ Per C.b r ∧
      ∀ i, i<18 → ¬ C.mate m h i → C.mate r 87372 i ∧ C.mate r 174744 i := by
    rcases lift with e|e|e
    · subst m; exact ⟨262116,.inl rfl,Nat.dvd_refl _,C.bp,tri⟩
    · refine ⟨m,hm,Nat.dvd_refl _,?_,tri⟩
      rcases hm with rfl|rfl
      · exact C.bp
      · exact e
    · exact ⟨262116,.inl rfl,by rcases hm with rfl|rfl <;> decide,C.bp,e⟩
  obtain ⟨r,hr,d,p,u⟩ := q
  constructor
  · intro z
    obtain ⟨k,hk,e⟩ := (u i hi z).2
    obtain ⟨l,_,_,one⟩ := C.til (t+87372)
    have v := (one j hj y).symm.trans (one k hk ((C.matchNeg hr p e t).symm.trans x))
    subst k
    have w := (step_arith hm (.inr (lift_mod d e))).1
    exact ⟨stable _ _ hi hj z w,w⟩
  · intro z
    obtain ⟨k,hk,e⟩ := (u j hj z).1
    obtain ⟨l,_,_,one⟩ := C.til t
    have v := (one i hi x).symm.trans (one k hk ((C.matchPos hr p e t).symm.trans y))
    subst k
    exact stable _ _ hj hi z (step_arith hm (.inl (lift_mod d e))).1


theorem partition {m h : Nat} (hm : m=262116 ∨ m=131058) (hh : h=m/2)
    (inj : ∀ i j, i<18 → j<18 → C.a i%m=C.a j%m → i=j)
    (tri : ∀ i, i<18 → ¬ C.mate m h i → C.mate m 87372 i ∧ C.mate m 174744 i)
    (stable : ∀ i j, i<18 → j<18 → ¬ C.mate m h i →
      C.a i%(m/3)=C.a j%(m/3) → ¬ C.mate m h j)
    (lift : m=262116 ∨ Per C.b 131058 ∨
      (∀ i, i<18 → ¬ C.mate m h i → C.mate 262116 87372 i ∧ C.mate 262116 174744 i)) :
    ∃ i j, ∀ k, k<18 → ¬ C.mate m h k →
      C.a k%(m/3)=C.a i%(m/3) ∨ C.a k%(m/3)=C.a j%(m/3) := by
  classical
  subst h
  let P := fun i => decide (C.mate m (m/2) i)
  let S := fun i => decide (¬ C.mate m (m/2) i)
  let l := fun i => C.a i%m/(m/3)
  let c := fun i => C.a i%(m/3)
  have lt (i) (_ : i<18) : l i<3 := by unfold l; rcases hm with rfl|rfl <;> omega
  have linj (i j) (hi : i<18) (hj : j<18) (e : c i=c j) (f : l i=l j) : i=j :=
    inj _ _ hi hj (layer_unique (q:=m/3) (by rcases hm with rfl|rfl <;> decide) e f)
  have hiPair : ∃ v, sum (fun i => (P i).toNat) 18=v*2 := by
    let L := fun i => C.a i%m/(m/2)
    let D := fun i => C.a i%(m/2)
    have Llt (i) (_ : i<18) : L i<2 := by unfold L; rcases hm with rfl|rfl <;> omega
    refine ⟨sum (bottom P L) 18,layers P L D (by decide) Llt ?_ ?_⟩
    · intro i j hi hj e f
      exact inj _ _ hi hj (layer_unique (q:=m/2) (by rcases hm with rfl|rfl <;> decide) e f)
    · intro i hi si y hy
      obtain ⟨j,hj,e⟩ := of_decide_eq_true si
      obtain ⟨a,b,ne⟩ := pair_arith hm e
      have lt1 := Llt i hi
      have lt2 := Llt j hj
      have z : L i≠L j := ne
      by_cases t : L i=y
      · exact ⟨i,hi,si,rfl,t⟩
      · exact ⟨j,hj,decide_eq_true ⟨i,hi,a⟩,b.symm,by omega⟩
  have full (i) (hi : i<18) (si : S i) (y) (hy : y<3) :
      ∃ j, j<18 ∧ S j ∧ c j=c i ∧ l j=y := by
    have a := of_decide_eq_true si
    obtain ⟨⟨j,hj,e⟩,⟨k,hk,f⟩⟩ := tri i hi a
    obtain ⟨b,ij⟩ := step_arith hm (.inl e)
    obtain ⟨g,ik⟩ := step_arith hm (.inr f)
    have jk := tri_arith hm e f
    have bij : l i≠l j := fun q => ij (congrArg (fun t => C.a t%m) (linj i j hi hj b q))
    have bik : l i≠l k := fun q => ik (congrArg (fun t => C.a t%m) (linj i k hi hk g q))
    have bjk : l j≠l k := fun q =>
      jk (congrArg (fun t => C.a t%m) (linj j k hj hk (b.symm.trans g) q))
    by_cases t : l i=y
    · exact ⟨i,hi,si,rfl,t⟩
    by_cases u : l j=y
    · exact ⟨j,hj,decide_eq_true (stable _ _ hi hj a b),b.symm,u⟩
    have lt1 := lt i hi
    have lt2 := lt j hj
    have lt3 := lt k hk
    exact ⟨k,hk,decide_eq_true (stable _ _ hi hk a g),g.symm,by omega⟩
  have hiTri := layers S l c (by decide) lt linj full
  have all : sum (fun i => (P i).toNat+(S i).toNat) 18 = 18*1 := by
    apply total
    intro i _
    by_cases e : C.mate m (m/2) i <;> simp [P,S,e]
  rw [Net.add] at all
  obtain ⟨v,hv⟩ := hiPair
  have le : sum (bottom S l) 18 ≤ 2 := by
    by_cases z : sum (bottom S l) 18 ≤ 2
    · exact z
    have cnt : 12 ≤ sum (fun i => (S i).toNat) 18 := by omega
    exfalso
    apply Proj.triples18 (w:=C.w) C.sep C.per C.flip C.til S c cnt
    · exact fun i _ _ => layer_cap l c lt linj i
    intro t i j hi hj x y
    obtain ⟨r,u⟩ := C.stableClasses hm tri stable lift t i j hi hj x y
    constructor
    · exact decide_eq_decide.mpr ⟨fun z => (r z).1,u⟩
    · intro q; exact (r (of_decide_eq_true q)).2
  obtain ⟨i,j,h⟩ := twoLow le
  refine ⟨i,j,fun k hk a => ?_⟩
  obtain ⟨x,hx,s,e,t⟩ := full k hk (decide_eq_true a) 0 (by decide)
  have z : bottom S l x=1 := by simp [bottom,s,t]
  rcases h x hx z with rfl|rfl
  · exact .inl e.symm
  · exact .inr e.symm

end Ex.Code
#check @Ex.Code.partition
#print axioms Ex.Code.partition


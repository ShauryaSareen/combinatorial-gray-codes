import DoubleCount

/-! Remove one position orbit at a time. Group fixed words by the common digit
on that orbit. Each sum of signs is nonnegative. -/
namespace W1
open Classical
noncomputable section
variable {n q k : Nat} {h : 0<n} {A L : Fin n → Prop}

def Fixed (D : AllWords n q) (h : 0<n) (k : Nat) (A : Fin n → Prop) :=
  D.words.filter (fun w => decide (Valid A q w ∧ rot h k w=w))
def total (D : AllWords n q) (h : 0<n) (k : Nat) (A : Fin n → Prop) :=
  T (Fixed D h k A) signed

variable (D : AllWords n q)
theorem memFixed (w) : w∈Fixed D h k A ↔ Valid A q w ∧ rot h k w=w := by
  rw [Fixed,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun s => s.2,fun s => ⟨(D.mem _).mpr (fun j => ⟨(s.1 j).1,fun _ => trivial⟩),s⟩⟩

theorem noActive (p : ∀ i, ¬A i) : total D h k A=1 := by
  have z : K 0∈Fixed D h k A := (memFixed D _).mpr ⟨fun _ => by simp [K],rfl⟩
  rw [total,T_solo (show (Fixed D h k A).Nodup from D.uniq.sublist List.filter_sublist) z]
  · simp [signed,wtK,sign]
  intro w m ne
  have v := ((memFixed D _).mp m).1
  exact (ne (funext (fun i => byContradiction (fun a => p i ((v i).2 a))))).elim

theorem whole (h : 0<n) (k) : total D h k (U n)=contrib h D k := by
  unfold total Fixed contrib
  rw [T_filter _ (fun w => Valid (U n) q w ∧ rot h k w=w)]
  apply T_congr
  intro w m
  have v := (D.mem w).mp m
  simp [v,V] at *

def invariant (h : 0<n) (k : Nat) (A : Fin n → Prop) := ∀ i, A (sh h k i) ↔ A i
def minus (A L : Fin n → Prop) := fun i => A i ∧ ¬L i

theorem sliceDigits (i) (_a : A i) (l : L i) (j : invariant h k L)
    (u : ∀ r, L r → A r) (m : ∀ w, rot h k w=w → ∀ r, L r → w r=w i)
    (b) (t : b≤q) :
    T ((Fixed D h k A).filter (fun w => decide (w i=b))) signed =
    sign (size L*b)*total D h k (minus A L) := by
  let B := minus A L
  let add := fun w => plus (mark L b) w
  have zero : ∀ w, Valid B q w → ∀ r, L r → w r=0 := by
    intro w v r p
    exact byContradiction (fun ne => ((v r).2 ne).2 p)
  have val : ∀ w, w∈Fixed D h k B → add w ∈ (Fixed D h k A).filter (fun z => decide (z i=b)) := by
    intro w vw
    obtain ⟨v,e⟩ := (memFixed D _).mp vw
    rw [List.mem_filter,memFixed,decide_eq_true_eq]
    refine ⟨⟨?_,?_⟩,by simp [add,plus,mark,l,zero _ v _ l]⟩
    · intro r
      by_cases g : L r
      · simp [add,plus,mark,g,zero _ v _ g,t,u r g]
      simp only [add,plus,mark,if_neg g,Nat.zero_add]
      exact ⟨(v _).1,fun ne => ((v _).2 ne).1⟩
    funext r
    have eq : w (sh h k r)=w r := congrFun e r
    simp [rot,add,plus,mark,j r,eq]
  rw [T_map (r:=(Fixed D h k A).filter (fun w => decide (w i=b))) (l:=Fixed D h k B) (D.uniq.sublist List.filter_sublist)
    ((D.uniq.sublist List.filter_sublist).sublist List.filter_sublist) add]
  · unfold total
    rw [←T_mul]
    apply T_congr
    intro w _
    simp [add,signed,wPlus,wtMark,sign_add]
  · intro x _ y _ e
    funext r
    exact Nat.add_left_cancel (congrFun e r)
  intro w
  constructor
  · intro g
    rw [List.mem_filter,memFixed,decide_eq_true_eq] at g
    obtain ⟨⟨v,r⟩,e⟩ := g
    refine ⟨cut (fun i => ¬L i) w,(memFixed D _).mpr ⟨?_,?_⟩,?_⟩
    · intro d
      by_cases g : L d
      · simp [cut,g]
      simpa [cut,g,B,minus] using v d
    · funext d
      have eq : w (sh h k d)=w d := congrFun r d
      simp [rot,cut,j d,eq]
    funext d
    by_cases g : L d
    · simp [add,plus,mark,cut,g,m _ r d g,e]
    simp [add,plus,mark,cut,g]
  rintro ⟨z,c,rfl⟩;exact val z c

theorem productRule (i) (a : A i) (l : L i) (j : invariant h k L)
    (u : ∀ r, L r → A r) (m : ∀ w, rot h k w=w → ∀ r, L r → w r=w i) :
    total D h k A=T (List.range (q+1)) (fun b => sign (size L*b))*total D h k (minus A L) := by
  let F := fun w : W n => fun b => if w i=b then signed w else 0
  rw [←T_times]
  calc
    _ = T (Fixed D h k A) (fun w => T (List.range (q+1)) (F w)) := by
      apply T_congr
      intro w g
      have d := (((memFixed D _).mp g).1 i).1
      rw [T_solo List.nodup_range (List.mem_range.mpr (show w i<q+1 by omega))]
      · simp [F]
      intro b _ ne; simp [F,Ne.symm ne]
    _ = T (List.range (q+1)) (fun b => T (Fixed D h k A) (fun w => F w b)) := T_swap _ _ F
    _ = _ := by
      apply T_congr
      intro b e
      have z := sliceDigits D i a l j u m b (Nat.le_of_lt_succ (List.mem_range.mp e))
      rw [T_filter _ (fun w : W n => w i=b)] at z
      exact z

theorem good (h : 0<n) (k : Nat) (A : Fin n → Prop) (a : invariant h k A) :
    0≤total D h k A := by
  induction t : size A using Nat.strongRecOn generalizing A with
  | ind b ih =>
    by_cases v : ∃ i, A i
    · obtain ⟨i,e⟩ := v
      let L := fun j => A j ∧ ∀ w, rot h k w=w → w j=w i
      have l : L i := ⟨e,fun _ _ => rfl⟩
      have j : invariant h k L := by
        intro j
        unfold L
        rw [a]
        constructor
        · exact fun g => ⟨g.1,fun w r => (congrFun r j).symm.trans (g.2 _ r)⟩
        exact fun g => ⟨g.1,fun w r => (congrFun r j).trans (g.2 _ r)⟩
      rw [productRule D i e l j (fun _ g => g.1) (fun w r _ g => g.2 w r)]
      apply Int.mul_nonneg (sumSigns _ _)
      have s : size (minus A L)<b := by
        rw [←t];exact sizeLt (fun _ z => z.1) i (fun z => z.2 l) e
      exact ih _ s _ (fun r => by simp [minus,a r,j r]) rfl
    rw [noActive D (fun i r => v ⟨i,r⟩)];omega

theorem contribNN (h : 0<n) (k : Nat) : 0≤contrib h D k := by
  rw [←whole];exact good D h k _ (fun _ => Iff.rfl)

theorem evenFactor (l b : Nat) (e : l%2=0) :
    T (List.range b) (fun j => sign (l*j))=(b:Int) := by
  rw [T_congr (g:=fun _ => 1) (fun j _ => by simp [sign,Nat.mul_mod l j 2,e]),T_const]
  simp

theorem sizeU (n : Nat) : size (U n)=n := by
  rw [sizeList (l:=List.finRange n) (nd n) (by simp [U]),List.length_finRange]

theorem sizePart (u : ∀ r, L r → A r) : size A=size L+size (minus A L) := by
  have e : mark A 1=plus (mark L 1) (mark (minus A L) 1) := by
    funext i;by_cases l : L i
    · simp [plus,mark,minus,l,u _ l]
    simp [plus,mark,minus,l]
  unfold size
  rw [e,wPlus]
end
end W1

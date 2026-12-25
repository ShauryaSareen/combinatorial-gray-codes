import Std
/-! Hall's theorem with capacities, including parallel incidences.
The proof splits tight sets. It uses only Lean's standard library. -/
namespace Allocation
open Classical
variable {A B : Type} {X : List A} {Y : List B} {x : A} {S : A → Prop}
noncomputable def part (X : List A) (S : A → Prop) := X.filter (fun i => decide (S i))
noncomputable def cnt (X : List A) (S : A → Prop) := (part X S).length
@[simp] theorem mem : x∈part X S ↔ x∈X ∧ S x := by simp [part]
theorem nd (d : X.Nodup) (S : A → Prop) : (part X S).Nodup := List.filter_sublist.nodup d
@[simp] theorem nil (S : A → Prop) : cnt [] S=0 := rfl
theorem cons (x : A) (X : List A) (S : A → Prop) :
    cnt (x::X) S=cnt X S + if S x then 1 else 0 := by
  by_cases h : S x <;> simp [cnt,part,h]
theorem mono (X : List A) (S T : A → Prop) (f : ∀ i ∈ X, S i → T i) : cnt X S ≤ cnt X T := by
  induction X with
  | nil => simp
  | cons i X ih =>
    have a := f i (by simp)
    have t := ih (fun i m => f i (by simp [m]))
    rw [cons,cons]
    split <;> split <;> first | omega | contradiction | grind
theorem pos : 0<cnt X S ↔ ∃ x∈X, S x := by simp [cnt,part,List.length_filter_pos_iff]
theorem union (X : List A) (S T : A → Prop) :
    cnt X (fun i => S i ∨ T i)=cnt X S+cnt (part X (fun i => ¬S i)) T := by
  induction X with
  | nil => simp [part]
  | cons i X ih =>
    rw [cons,cons]
    by_cases a : S i
    · rw [show part (i::X) (fun j => ¬ S j)=part X (fun j => ¬S j) by simp [part,a]]
      simp [a,ih];omega
    rw [show part (i::X) (fun j => ¬ S j)=i::part X (fun j => ¬S j) by simp [part,a]]
    rw [cons]; simp [a,ih];omega
theorem split (X : List A) (S : A → Prop) :
    cnt X S + cnt X (fun i => ¬S i) = X.length := by
  induction X with
  | nil => simp
  | cons i X ih =>
    rw [cons,cons];by_cases h : S i <;> simp [h] <;> omega
theorem both (X : List A) (S T : A → Prop) :
    cnt (part X S) T=cnt X (fun i => S i ∧ T i) := by
  unfold cnt part
  rw [List.filter_filter]
  exact congrArg List.length (List.filter_congr (by intros; simp [Bool.and_comm]))
theorem single (d : X.Nodup) (x : A) (m : x∈X) : cnt X (·=x)=1 := by
  induction X with
  | nil => simp at m
  | cons i X ih =>
    rw [cons]
    rcases List.mem_cons.mp m with rfl|k
    · have z : ¬0<cnt X (·=x) := by simp [pos,(List.nodup_cons.mp d).1]
      simp;omega
    have n : i≠x := fun e => (List.nodup_cons.mp d).1 (e.symm ▸ k)
    simp [n,ih (List.nodup_cons.mp d).2 k]

def Covers (X : List A) (Y : List B) (R : A → B → Prop) (S : A → Prop) (T : B → Prop) :=
  ∀ i∈X, S i → ∀ j∈Y, R i j → T j
def Hall (X : List A) (Y : List B) (R : A → B → Prop) :=
  ∀ S T, Covers X Y R S T → cnt X S ≤ cnt Y T
def Matching (X : List A) (Y : List B) (R : A → B → Prop) :=
  ∃ f : A → Option B, (∀ i∈X, ∃ j∈Y, f i=some j ∧ R i j) ∧
    ∀ i∈X, ∀ j∈X, f i=f j → i=j

variable {R : A → B → Prop} {T : B → Prop}
theorem join (S : A → Prop) (T : B → Prop)
    (l : Matching (part X S) (part Y T) R)
    (r : Matching (part X (fun i => ¬S i)) (part Y (fun i => ¬T i)) R) :
    Matching X Y R := by
  obtain ⟨f,a,b⟩ := l
  obtain ⟨g,c,d⟩ := r
  refine ⟨fun i => if S i then f i else g i,?_,?_⟩
  · intro i h
    dsimp only
    split
    next t =>
      obtain ⟨j,m,k⟩ := a i (mem.mpr ⟨h,t⟩)
      exact ⟨j,(mem.mp m).1,k⟩
    next t =>
      obtain ⟨j,m,k⟩ := c i (mem.mpr ⟨h,t⟩)
      exact ⟨j,(mem.mp m).1,k⟩
  have sep (i j) (u : i∈part X S) (v : j∈part X (fun i => ¬S i)) : f i≠g j := by
    obtain ⟨y,m,e,_⟩ := a _ u
    obtain ⟨z,n,t,_⟩ := c _ v
    rw [e,t]
    exact fun h => (mem.mp n).2 (Option.some.inj h ▸ (mem.mp m).2)
  intro i mi j mj
  dsimp only
  split <;> split
  · exact b i (mem.mpr ⟨mi,by assumption⟩) j (mem.mpr ⟨mj,by assumption⟩)
  · exact fun e => False.elim (sep i j (mem.mpr ⟨mi,by assumption⟩) (mem.mpr ⟨mj,by assumption⟩) e)
  · exact fun e => False.elim (sep j i (mem.mpr ⟨mj,by assumption⟩) (mem.mpr ⟨mi,by assumption⟩) e.symm)
  exact d i (mem.mpr ⟨mi,by assumption⟩) j (mem.mpr ⟨mj,by assumption⟩)

theorem hall (X : List A) (Y : List B) (d : X.Nodup) (g : Y.Nodup)
    (h : Hall X Y R) : Matching X Y R := by
  by_cases e : X=[]
  · subst X; exact ⟨fun _ => none,by simp⟩
  by_cases tight : ∃ S T, 0<cnt X S ∧ cnt X S<X.length ∧
      Covers X Y R S T ∧ cnt X S=cnt Y T
  · obtain ⟨S,T,u,v,c,t⟩ := tight
    have l : Hall (part X S) (part Y T) R := by
      intro P Q a
      rw [both,both]
      apply h
      rintro i m ⟨s,p⟩ j n r
      have z := c i m s j n r
      exact ⟨z,a i (mem.mpr ⟨m,s⟩) p j (mem.mpr ⟨n,z⟩) r⟩
    have r : Hall (part X (fun i => ¬S i)) (part Y (fun i => ¬T i)) R := by
      intro P Q a
      have j := h (fun i => S i ∨ P i) (fun i => T i ∨ Q i) (by
        intro i m p j n w
        by_cases s : S i
        · exact .inl (c i m s j n w)
        by_cases z : T j
        · exact .inl z
        exact .inr (a i (mem.mpr ⟨m,s⟩) (p.resolve_left s) j (mem.mpr ⟨n,z⟩) w))
      rw [union,union,t] at j
      exact Nat.le_of_add_le_add_left j
    have p : (part X S).length<X.length := v
    have q : (part X (fun i => ¬S i)).length<X.length := by
      change cnt X (fun i => ¬S i)<_
      have := split X S; omega
    exact join S T (hall _ _ (nd d _) (nd g _) l) (hall _ _ (nd d _) (nd g _) r)
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ e
  have a := h (·=x) (R x) (by rintro i _ rfl j _ k; exact k)
  rw [single d x m] at a
  obtain ⟨y,n,k⟩ := pos.mp a
  have l : Matching (part X (·=x)) (part Y (·=y)) R := by
    refine ⟨fun _ => some y,?_,?_⟩
    · intro i t;rw [(mem.mp t).2];exact ⟨y,mem.mpr ⟨n,rfl⟩,rfl,k⟩
    intro i t j v _
    exact (mem.mp t).2.trans (mem.mp v).2.symm
  have z := split X (·=x)
  rw [single d x m] at z
  have p : (part X (fun i => i≠x)).length<X.length := by
    change cnt X (fun i => ¬i=x)<_;omega
  have r : Hall (part X (fun i => i≠x)) (part Y (fun i => i≠y)) R := by
    intro P Q b
    let S := fun i => i≠x ∧ P i
    let T := fun j => j=y ∨ Q j
    have c : Covers X Y R S T := by
      rintro i v ⟨s,t⟩ j w a
      exact or_iff_not_imp_left.mpr (fun e => b i (mem.mpr ⟨v,s⟩) t j (mem.mpr ⟨w,e⟩) a)
    rw [both]
    change cnt X S ≤ _
    have u : cnt X S<X.length := Nat.lt_of_le_of_lt
      (mono X S (fun i => i≠x) (fun _ _ g => g.1)) p
    by_cases o : 0<cnt X S
    · have w := h S T c
      have i : cnt X S ≠ cnt Y T := fun f => tight ⟨S,T,o,u,c,f⟩
      unfold T at i w
      rw [union,single g y n] at i w
      change cnt X S ≤ cnt (part Y (fun j => ¬j=y)) Q
      omega
    omega
  exact join (·=x) (·=y) l (hall _ _ (nd d _) (nd g _) r)
termination_by X.length
decreasing_by all_goals assumption

theorem plus (X U : List A) (S : A → Prop) :
    cnt (X++U) S=cnt X S+cnt U S := by simp [cnt,part]
theorem allCount (X : List A) (S : A → Prop) (v : ∀ x∈X, S x) :
    cnt X S=X.length := by
  unfold cnt part
  rw [List.filter_eq_self.mpr (by simpa using v)]

/-- Sum the degrees by first counting incidences per left endpoint. -/
noncomputable def mass (X : List A) (f : A → Nat) := (X.map f).sum
theorem expand {I : Type} (L : List I) (a : I → A)
    (d : X.Nodup) (u : ∀ i∈L, a i∈X) (S : A → Prop) :
    mass (part X S) (fun x => cnt L (fun i => a i=x)) = cnt L (fun i => S (a i)) := by
  induction L with
  | nil =>
    simp only [mass,nil]; generalize part X S = U; induction U <;> simp_all
  | cons i L ih =>
    have z := u i (by simp)
    have k := ih (fun j m => u j (by simp [m]))
    have b : ∀ U : List A,
        mass U (fun x => cnt (i::L) (fun j => a j=x)) =
        mass U (fun x => cnt L (fun j => a j=x)) + cnt U (fun x => x=a i) := by
      intro U
      induction U with
      | nil => simp [mass]
      | cons x U w =>
        simp only [mass,List.map_cons,List.sum_cons,cons] at *
        by_cases e : x=a i
        · simp [e] at *;omega
        simp [e,Ne.symm e] at *;omega
    rw [b,k,cons]
    by_cases v : S (a i)
    · rw [single (nd d _) _ (mem.mpr ⟨z,v⟩),if_pos v]
    have q : ¬0<cnt (part X S) (·=a i) := by simp [pos,v]
    rw [if_neg v]; omega

theorem lower (X : List A) (f : A → Nat) (d : Nat) (a : ∀ x∈X, d≤f x) :
    X.length*d≤mass X f := by
  induction X with
  | nil => simp [mass]
  | cons x X ih =>
    have p := a x (by simp)
    have t := ih (fun i m => a i (by simp [m]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega
theorem upper (X : List A) (f : A → Nat) (d : Nat) (a : ∀ x∈X, f x≤d) :
    mass X f≤X.length*d := by
  induction X with
  | nil => simp [mass]
  | cons x X ih =>
    have p := a x (by simp)
    have t := ih (fun i m => a i (by simp [m]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def copies (Y : List B) (L : Nat) := Y.flatMap fun j => (List.range L).map (j,·)

theorem copyMem {L : Nat} {z : B × Nat} : z∈copies Y L ↔ z.1∈Y ∧ z.2<L := by
  cases z; simp [copies]
theorem copyND (g : Y.Nodup) (L : Nat) : (copies Y L).Nodup := by
  induction Y with
  | nil => simp [copies]
  | cons y Y ih =>
    obtain ⟨z,w⟩ := List.nodup_cons.mp g
    rw [show copies (y::Y) L=((List.range L).map (y,·))++copies Y L by simp [copies]]
    refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ?_,ih w,?_⟩
    · exact List.nodup_range.imp (fun ne e => ne (congrArg Prod.snd e))
    rintro a t b u rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    exact z (copyMem.mp u).1

theorem copyCount (Y : List B) (L : Nat) (T : B → Prop) :
    cnt (copies Y L) (fun z => T z.1) = cnt Y T*L := by
  induction Y with
  | nil => simp [copies]
  | cons y Y ih =>
    rw [show copies (y::Y) L=((List.range L).map (y,·))++copies Y L by simp [copies]]
    rw [plus,ih,cons,Nat.add_mul]
    by_cases h : T y
    · simp [cnt,part,List.filter_map,h,Function.comp_def,Nat.add_comm,List.filter_eq_self.mpr (show ∀ i∈List.range L, true=true by simp)]
    simp [cnt,part,List.filter_map,h,Function.comp_def]

/-- An incidence can appear repeatedly. Exact row degrees and simple
adjacency are unnecessary. Each returned slot index lies in [0,L). -/
theorem allocate {I : Type} (d : X.Nodup) (g : Y.Nodup) (E : List I)
    (a : I → A) (b : I → B)
    (ends : ∀ e∈E, a e∈X ∧ b e∈Y ∧ R (a e) (b e))
    (D U L : Nat) (posD : 0<D) (cap : U≤L*D)
    (lo : ∀ x∈X, D ≤ cnt E (fun e => a e=x))
    (hi : ∀ y∈Y, cnt E (fun e => b e=y) ≤ U) :
    Matching X (copies Y L) (fun x y => R x y.1) := by
  apply hall _ _ d (copyND g L)
  intro S V w
  let T : B → Prop := fun y => ∃ x∈X, S x ∧ R x y
  have l := lower (part X S) (fun x => cnt E (fun e => a e=x)) D
    (fun x h => lo x (mem.mp h).1)
  have u := upper (part Y T) (fun y => cnt E (fun e => b e=y)) U
    (fun y h => hi y (mem.mp h).1)
  rw [expand E a d (fun i m => (ends i m).1) S] at l
  rw [expand E b g (fun i m => (ends i m).2.1) T] at u
  have z := mono E (fun e => S (a e)) (fun e => T (b e))
    (fun i m h => ⟨a i,(ends i m).1,h,(ends i m).2.2⟩)
  apply Nat.le_trans _ (mono (copies Y L) (fun z => T z.1) V (by
    rintro j m ⟨i,t,r,k⟩
    exact w i t r j m k))
  rw [copyCount]
  apply Nat.le_of_mul_le_mul_right _ posD
  rw [Nat.mul_assoc]
  exact Nat.le_trans l (Nat.le_trans z (Nat.le_trans u (Nat.mul_le_mul_left _ cap)))

/-- Parent slots in the vertical layer of the cell forest. U is the
multiplicity bound from the upper cells. L is the ceiling U / D. -/
theorem vertical {I : Type} (d : X.Nodup) (g : Y.Nodup) (E : List I)
    (a : I → A) (b : I → B)
    (ends : ∀ e∈E, a e∈X ∧ b e∈Y ∧ R (a e) (b e))
    (p m t : Nat) (hp : 3≤p) (ht : 2≤t) (hm : t≤m)
    (lo : ∀ x∈X, cnt E (fun e => a e=x)=p*(m-t+1))
    (hi : ∀ y∈Y, cnt E (fun e => b e=y) ≤ (if p=3 then 2 else 1)*t) :
    let D := p*(m-t+1)
    let U := (if p=3 then 2 else 1)*t
    let L := (U+D-1)/D
    Matching X (copies Y L) (fun x y => R x y.1) ∧ (2*t≤m+1 → L=1) := by
  intro D U L
  have hD : 0<D := Nat.mul_pos (by omega) (by omega)
  have hU : 0<U := by unfold U;split <;> omega
  have bound : U ≤ L*D := by
    have z := Nat.mod_add_div (U+D-1) D
    have w := Nat.mod_lt (U+D-1) hD
    unfold L
    rw [Nat.mul_comm];omega
  refine ⟨allocate d g E a b ends D U L hD bound (fun x h => Nat.le_of_eq (lo x h).symm) hi,?_⟩
  intro s
  have k : U≤D := by
    have j := Nat.mul_le_mul_left p (show t≤m-t+1 by omega)
    apply Nat.le_trans _ j
    exact Nat.mul_le_mul_right t (by split <;> omega)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
  exact (Nat.le_div_iff_mul_le hD).mpr (by omega)
end Allocation

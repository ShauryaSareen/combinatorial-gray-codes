import Stage
namespace DD.Blocks
variable {α : Type} {v w x y : α} {l : List α} {i j k : Nat} {E : α → α → Prop}

def cut (l : List α) (i j : Nat) := (l.drop i).take (j-i)
theorem cut_join (l : List α) (a : i≤j) (b : j≤k) :
    cut l i j ++ cut l j k=cut l i k := by
  unfold cut
  rw [show k-i=(j-i)+(k-j) by omega,List.take_add,List.drop_drop,show i+(j-i)=j by omega]

theorem cut_all (l : List α) : cut l 0 l.length=l := by simp [cut]

def At (l : List α) (i : Nat) (v : α) := ∃ p : i<l.length, l[i]=v
theorem At.lt (a : At l i v) : i<l.length := a.choose
theorem At.uniq (a : At l i x) (b : At l i y) : x=y := a.choose_spec.symm.trans b.choose_spec
theorem At.mem (a : At l i x) : x∈l := List.mem_iff_getElem.mpr ⟨_,a⟩

theorem At.one (a : At l i x) : cut l i (i+1)=[x] := by
  rw [cut,List.drop_eq_getElem_cons a.lt,a.choose_spec];simp

theorem At.next (a : At l i x) (b : At l (i+1) y) : Link x y l := by
  refine ⟨l.take i,l.drop (i+2),?_⟩
  conv => lhs;rw [←List.take_append_drop i l,List.drop_eq_getElem_cons a.lt,
    List.drop_eq_getElem_cons b.lt,a.choose_spec,b.choose_spec]

theorem At.posEq (a : At l i x) (b : At l j x) (nd : l.Nodup) : i=j := by
  have h := List.pairwise_iff_getElem.mp nd
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun e => h j i b.lt a.lt e (b.choose_spec.trans a.choose_spec.symm))
  exact Nat.le_of_not_gt (fun e => h i j a.lt b.lt e (a.choose_spec.trans b.choose_spec.symm))

theorem positions (e : Link x y l) : ∃ i, At l i x ∧ At l (i+1) y := by
  obtain ⟨u,v,rfl⟩ := e
  refine ⟨u.length,⟨by simp,?_⟩,⟨by simp,?_⟩⟩ <;> rw [List.getElem_append_right (by omega)] <;> simp

theorem in_cut (a : x∈cut l i j) : ∃ k, i≤k ∧ k<j ∧ At l k x := by
  obtain ⟨t,p,e⟩ := List.mem_iff_getElem.mp a
  unfold cut at p e
  rw [List.getElem_take,List.getElem_drop] at e
  simp at p
  exact ⟨i+t,by omega,by omega,by exact ⟨by omega,e⟩⟩

theorem routeCut (a : At l i x) (b : At l j y) (ij : i≤j)
    (step : ∀ t u v, i≤t → t<j → At l t u → At l (t+1) v → E u v) :
    Route E x (cut l i (j+1)) y := by
  induction j generalizing y with
  | zero =>
    have z : i=0 := by omega
    subst i;rw [a.one,a.uniq b];exact .one _
  | succ j ih =>
    by_cases h : i=j+1
    · subst i;rw [a.one,a.uniq b];exact .one _
    have p : j<l.length := Nat.lt_trans (by omega) b.lt
    have q : At l j l[j] := ⟨p,rfl⟩
    have r := (ih q (by omega) (fun t u v e f => step t u v e (by omega))).join
      (step j _ _ (by omega) (by omega) q b) (Route.one y)
    rw [←b.one,cut_join l ij (by omega)] at r;exact r

theorem routeEnds (r : Route E x l y) : At l 0 x ∧ At l (l.length-1) y := by
  induction r with
  | one => simp [At]
  | @join a b c d l m _ _ _ u v =>
    have U := u.1.lt
    have V := v.1.lt
    refine ⟨⟨by simp;omega,?_⟩,⟨by simp;omega,?_⟩⟩
    · rw [List.getElem_append_left U];exact u.1.choose_spec
    rw [List.getElem_append_right (by simp;omega)]
    simpa only [show (l++m).length-1-l.length=m.length-1 by simp;omega] using v.2.choose_spec

theorem markedPair {p : α → Bool} {R : α → α → Prop} (s : (l.filter p).Pairwise R)
    (a : At l i x) (b : At l j y) (hx : p x=true) (hy : p y=true) (ij : i<j) : R x y := by
  have e := List.take_append_drop (i+1) l
  rw [← e,List.filter_append] at s
  apply (List.pairwise_append.mp s).2.2 x _ y
  · refine List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨j-(i+1),by simp;have := b.lt;omega,?_⟩,hy⟩
    rw [List.getElem_drop];simpa [Nat.add_sub_of_le ij] using b.choose_spec
  refine List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨i,by simp;have := a.lt;omega,?_⟩,hx⟩
  rw [List.getElem_take];exact a.choose_spec
end DD.Blocks

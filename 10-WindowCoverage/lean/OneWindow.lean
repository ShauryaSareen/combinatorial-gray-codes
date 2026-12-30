import Rectangle
namespace Line
variable {q i k B m : Nat} {x w : W}

theorem ends.info (h : ends q i w) :
    w.length=i+2 ∧ valid q w ∧ 2 ≤ wt w := by
  obtain ⟨a,v,b,ha,ga,⟨e,g⟩,hb,gb,rfl⟩ := h
  simp [wt,ga,gb,e,g,List.countP_append,Nat.ne_of_gt ha,Nat.ne_of_gt hb]

theorem ends.full (h : ends q i w) (r : Reads x w) :
    ∃ j, j+(i+2) ≤ x.length ∧ w=(x.drop j).take (i+2) := by
  have le := h.info.1
  obtain ⟨a,v,b,ha,ga,⟨e,g⟩,hb,gb,rfl⟩ := h
  obtain ⟨j,d,s,r⟩ : ∃ j d s, x.drop j ++ Z d = (a::(v++[b]))++s := by
    rcases r with h|⟨j,s,r⟩
    · exact h
    cases j with
    | zero => exact ⟨0,0,s,by simpa [Z] using r⟩
    | succ j => simp [Z,List.replicate_succ] at r;omega
  have c := congrArg List.length r
  simp [Z,e] at c
  have u := congrArg (List.take (i+2)) r
  rw [List.take_append_of_le_length (by omega : i+2 ≤ (a::(v++[b])).length),
      List.take_of_length_le (by omega : (a::(v++[b])).length ≤ i+2)] at u
  by_cases h : i+2 ≤ (x.drop j).length
  · rw [List.take_append_of_le_length h] at u
    exact ⟨j,by simp at h;omega,u.symm⟩
  · rw [List.take_append, List.take_of_length_le (by omega),List.take_replicate] at u
    have f : 0 < min (i+2-(x.drop j).length) d := by simp at *;omega
    obtain ⟨l,hl⟩ : ∃ l, min (i+2-(x.drop j).length) d=l+1 :=
      ⟨_ - 1, Nat.sub_add_cancel f |>.symm⟩
    rw [hl,List.replicate_succ'] at u
    have u' := congrArg List.reverse u
    simp at u'
    omega

theorem wt_sub (i j : Nat) (x : W) : wt ((x.drop j).take i) ≤ wt x := by
  have aux (l : W) (n : Nat) : wt (l.take n) + wt (l.drop n) = wt l := by
    unfold wt
    rw [←List.countP_append,List.take_append_drop]
  have := aux x j
  have := aux (x.drop j) i
  omega

theorem allStarts (q k h : Nat) (hk : 2 ≤ k) (hq : 2 ≤ q) (_pos : 1 ≤ h)
    (a : Covers q k (k+h-1) B m) : (q-1)^2*q^(k-2) ≤ h*m := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  obtain ⟨y,p,t,_,c⟩ := a
  obtain ⟨D,d,l,e⟩ := (endWords q i hq).2
  obtain ⟨L,u,v⟩ := t.heavy
  simp [wt,Z,List.countP_replicate] at u
  let f := fun x : W => (List.range h).map (fun j => (x.drop j).take (i+2))
  have eq (M : List W) : (M.flatMap f).length = h*M.length := by
    induction M with
    | nil => simp
    | cons w M ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [f,Nat.mul_add,Nat.add_comm]
  have b : D.length ≤ (L.flatMap f).length := by
    apply le_of_subset d
    intro w hw
    have a := (e w).mp hw
    obtain ⟨x,hx,r⟩ := c w a.info.1 a.info.2.1
    obtain ⟨j,g,rfl⟩ := a.full r
    rw [t.info.2.2.2.1 _ hx] at g
    simp [Z] at g
    exact List.mem_flatMap.mpr ⟨x,v x hx (Nat.le_trans a.info.2.2 (wt_sub _ _ _)),
      List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
  rw [l,eq] at b
  rw [Nat.add_sub_cancel]
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))

theorem endLower (hk : 2 ≤ k) (hq : 2 ≤ q) (a : Covers q k k B m) :
    1+(q-1)^2*q^(k-2) ≤ m := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  obtain ⟨y,p,t,_,c⟩ := a
  obtain ⟨D,d,l,e⟩ := (endWords q i hq).2
  obtain ⟨L,u,v⟩ := t.heavy
  simp [wt,Z,List.countP_replicate] at u
  have b : D.length ≤ L.length := by
    apply le_of_subset d
    intro w hw
    have a := (e w).mp hw
    obtain ⟨x,hx,r⟩ := c w a.info.1 a.info.2.1
    obtain ⟨j,g,h⟩ := a.full r
    have f := t.info.2.2.2.1 _ hx
    simp [Z] at f
    have eq : w=x := by rw [h,show j=0 by omega,List.drop_zero,←f,List.take_length]
    rw [←eq] at hx
    exact v _ hx a.info.2.2
  have pos : 0 < (q-1)^2*q^i := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  rw [Nat.add_sub_cancel]
  omega

theorem firstNZ (v : W) : v=Z v.length ∨ ∃ a b u, 0 < b ∧ v=Z a++b::u := by
  induction v with
  | nil => exact .inl rfl
  | cons c v ih =>
    cases c with
    | zero =>
      rcases ih with e|⟨a,b,u,f,g⟩
      · exact .inl (congrArg (List.cons 0) e)
      · exact .inr ⟨a+1,b,u,f,congrArg (List.cons 0) g⟩
    | succ c => exact .inr ⟨0,_,v,by omega,rfl⟩

theorem endRead (hq : 2 ≤ q) (hw : w.length=i+2) (g : valid q w) :
    ∃ x, ends q i x ∧ Reads x w := by
  have z := valid_Z (q:=q) (by omega)
  rcases firstNZ w with e|⟨a,b,u,f,rfl⟩
  · exact ⟨_,⟨1,Z i,1,by decide,hq,⟨by simp [Z],z _⟩,by decide,hq,rfl⟩,
      .inr ⟨w.length,_,congrArg (fun t => t ++ _) e.symm⟩⟩
  simp only [valid_append,valid_cons] at g
  simp [Z] at hw
  cases a with
  | succ a =>
    exact ⟨_,⟨b,u++Z a,1,f,g.2.1,⟨by simp [Z];omega,by simp [g.2.2,z]⟩,by decide,hq,rfl⟩,
      .inr ⟨a+1,Z a++[1],by simp⟩⟩
  | zero =>
    rcases firstNZ u.reverse with e|⟨a,c,v,h,r⟩
    · have e' : u = Z (i+1) := by
        have eq := congrArg List.reverse e
        simpa [Z,show u.length=i+1 by omega] using eq
      refine ⟨_,⟨1,Z i,b,by decide,hq,⟨by simp [Z],z _⟩,f,g.2.1,rfl⟩,
        .inl ⟨(1::Z i).length,i+1,[],?_⟩⟩
      rw [← List.cons_append,List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,e']
      simp [Z]
    · have e : u=v.reverse++[c]++Z a := by simpa [Z] using congrArg List.reverse r
      subst u
      simp [Z] at hw
      simp only [valid_append,valid_cons] at g
      cases a with
      | zero =>
        exact ⟨_,⟨b,v.reverse,c,f,g.2.1,⟨by simp;omega,g.2.2.1.1⟩,
          h,g.2.2.1.2.1,rfl⟩,.inl ⟨0,0,[],by simp [Z]⟩⟩
      | succ a =>
        refine ⟨_,⟨1,Z a++b::v.reverse,c,by decide,hq,
          ⟨by simp [Z];omega,by simp [z,g.2.1,g.2.2.1.1]⟩,h,g.2.2.1.2.1,rfl⟩,
          .inl ⟨(1::Z a).length,a+1,[],?_⟩⟩
        rw [← List.cons_append,← List.cons_append,List.append_assoc (1::Z a),List.drop_append,
          List.drop_length,Nat.sub_self,List.drop_zero]
        simp [Z]

theorem endUpper (hk : 2 ≤ k) (hq : 2 ≤ q) (hb : k ≤ B) :
    Covers q k k B (1+(q-1)^2*q^(k-2)) := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨y,t⟩ := (endWords q i hq).1
  have a : Adj (Z (i+2)) (1::Z (i+1)) := ⟨[],Z (i+1),0,1,by decide,rfl,rfl⟩
  have b : Adj (1::Z (i+1)) (1::(Z i++[1])) :=
    ⟨1::Z i,[],0,1,by decide,by simp [Z,List.replicate_succ'],rfl⟩
  have u := ((Walk.one _).glue a (Walk.one _)).glue b t
  unfold Covers
  rw [show 1+(q-1)^2*q^i+1=1+1+(q-1)^2*q^i by omega]
  refine ⟨y,_,u,?_,?_⟩
  · intro x h
    have l := u.info.2.2.2.1 x h
    simp [Z] at l
    refine ⟨?_,Nat.le_trans List.countP_le_length (by omega)⟩
    rcases h with (rfl|rfl)|g
    · exact valid_Z (by omega) _
    · exact (valid_cons _ _ _).mpr ⟨hq,valid_Z (by omega) _⟩
    · exact g.info.2.1
  · intro w hw g
    obtain ⟨x,e,r⟩ := endRead hq hw g
    exact ⟨x,.inr e,r⟩

/-- Proposition 7, including both an optimal walk and minimality. -/
theorem proposition7 (q k B : Nat) (hq : 2 ≤ q) (hk : 2 ≤ k) (hb : k ≤ B) :
    Covers q k k B (1+(q-1)^2*q^(k-2)) ∧
    ∀ m, Covers q k k B m → 1+(q-1)^2*q^(k-2) ≤ m :=
  ⟨endUpper hk hq hb,fun _ a => endLower hk hq a⟩
end Line
#print axioms Line.proposition7
#print axioms Line.allStarts

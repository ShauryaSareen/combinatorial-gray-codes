import Packing
namespace Edits.Packing
variable {k B m : Nat} {X w : W}

theorem noNegative (h : packed w) (e : 2 ≤ w.length) (r : Reads X w) :
    ∃ i d s, X.drop i ++ Z d = w ++ s := by
  rcases r with r | ⟨a,s,ha⟩
  · exact r
  cases a with
  | zero => exact ⟨0,0,s,by simpa [Z] using ha⟩
  | succ a =>
    cases w with
    | nil => simp at e
    | cons b u =>
      have hb := head_one b u h
      subst b
      simp [Z,List.replicate_succ] at ha

theorem prefixSame {x r s : W} (h : x ++ r = w ++ s) (e : x.length = w.length) :
    w = x := (List.append_inj_left h e).symm

theorem tailCase (x : W) (d : Nat) (s : W)
    (h : x ++ Z d = w ++ s) (le : x.length ≤ w.length) :
    w = x ++ Z (w.length - x.length) := by
  have e := congrArg List.length h
  simp [Z] at e
  have E := congrArg (List.take w.length) h
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length] at E
  rw [List.take_append, List.take_of_length_le le, List.take_replicate,
      Nat.min_eq_left (show w.length-x.length ≤ d by omega)] at E
  exact E.symm

theorem shortReject (x : W) (d : Nat) (s : W) (h : x ++ Z d = w ++ s)
    (le : x.length+2 ≤ w.length) (a : packed w) : False := by
  have e := tailCase x d s h (by omega)
  rw [show w.length - x.length = w.length-x.length-2+2 by omega,
      show Z (w.length-x.length-2+2) = Z (w.length-x.length-2) ++ [false,false] by
        simp only [Z, List.replicate_succ', List.append_assoc, List.singleton_append]] at e
  rw [e, ← List.append_assoc] at a
  exact end00 _ a

theorem options (x y c : Bool) (u : W) (h : packed w)
    (e : w.length = u.length + 2) (r : Reads (x::y::(u++[c])) w) :
    w = x::y::u ∨ w = y::(u++[c]) ∨ w = (u++[c])++[false] := by
  obtain ⟨i,d,s,eq⟩ := noNegative h (by omega) r
  match i with
  | 0 =>
    left
    apply prefixSame (r:=c::Z d) (s:=s) _ (by simp [e])
    simpa using eq
  | 1 =>
    exact Or.inr (.inl (prefixSame (r:=Z d) eq (by simp [e])))
  | 2 =>
    change (u++[c]) ++ Z d = w ++ s at eq
    have t := tailCase _ _ _ eq (by simp [e])
    rw [show w.length - (u++[c]).length = 1 by simp; omega] at t
    exact .inr (.inr t)
  | i+3 =>
    exact False.elim (shortReject _ _ _ eq (by simp [List.length_drop]; omega) h)

theorem unique (hk : 2 ≤ k) (e : X.length = k+1) {v : W}
    (hw : w.length = k) (pw : packed w) (rw : Reads X w)
    (hv : v.length = k) (pv : packed v) (rv : Reads X v) : w = v := by
  match X with
  | [] | [_] => simp at e <;> omega
  | x::y::t =>
    match h : t.reverse with
    | [] =>
      have : t.length = 0 := by simpa using congrArg List.length h
      simp at e; omega
    | c::u =>
      have : t = u.reverse ++ [c] := by simpa using congrArg List.reverse h
      subst t
      simp at e
      have A := options x y c u.reverse pw (by simp; omega) rw
      have D := options x y c u.reverse pv (by simp; omega) rv
      rcases A with rfl|rfl|rfl <;> rcases D with rfl|rfl|rfl
      · rfl
      · exact adjacent x (y::u.reverse) c pw pv
      · exact False.elim (twoApart x y u.reverse c pw (by simpa using pv))
      · exact (adjacent x (y::u.reverse) c pv pw).symm
      · rfl
      · exact adjacent y (u.reverse++[c]) false pw pv
      · exact False.elim (twoApart x y u.reverse c pv (by simpa using pw))
      · exact (adjacent y (u.reverse++[c]) false pv pw).symm
      · rfl

theorem oneAtATime (hk : 2 ≤ k) (e : X.length = k+1) :
    num k (fun w => packed w ∧ Reads X w) ≤ 1 := by
  by_cases h : ∃ w : W, w.length = k ∧ packed w ∧ Reads X w
  · obtain ⟨w,hw,pw,rw⟩ := h
    exact num_one (x:=w) (fun _ l a => unique hk e l a.1 a.2 hw pw rw)
  · rw [num_none (by intro w hw ha; exact h ⟨w,hw,ha⟩)]
    exact Nat.zero_le _

theorem light (hk : 2 ≤ k) (e : X.count true ≤ 1) :
    num k (fun w => packed w ∧ Reads X w) = 0 := by
  apply num_none
  rintro w len ⟨pw,rw⟩
  obtain ⟨i,d,s,h⟩ := noNegative pw (by omega) rw
  have he := heavy w pw (by omega)
  have numh := congrArg (List.count true) h
  have numt := congrArg (List.count true) (List.take_append_drop i X)
  simp only [List.count_append, Z, List.count_replicate] at numt numh
  simp at numh
  omega

noncomputable def total (k : Nat) (v : PredW) :=
  num k (fun w => packed w ∧ Seen v w)

theorem increase {V : PredW} :
    total k (fun u => V u ∨ u = X) ≤
    total k V + num k (fun w => packed w ∧ Reads X w) := by
  apply num_split
  rintro w _ ⟨h,y,g,r⟩
  rcases g with g|rfl
  · exact .inl ⟨h,y,g,r⟩
  · exact .inr ⟨h,r⟩

theorem bounded {V : PredW} (hk : 2 ≤ k) (t : Trace B (Z (k+1)) X m V) :
    total k V ≤ m-1 ∧ (m=0 → X = Z (k+1)) := by
  induction t with
  | nil =>
    refine ⟨?_,fun _ => rfl⟩
    unfold total
    apply Nat.le_trans (m:=num k (fun w => packed w ∧ Reads (Z (k+1)) w))
    · apply num_mono
      rintro u _ ⟨p,z,rfl,r⟩
      exact ⟨p,r⟩
    · rw [light hk (by simp [Z, List.count_replicate])]
      exact Nat.zero_le _
  | @snoc x y d v t f l ih =>
    refine ⟨Nat.le_trans increase ?_,by omega⟩
    by_cases hd : d=0
    · have hy := f.weight
      rw [ih.2 hd] at hy
      simp [Z,List.count_replicate] at hy
      rw [light hk hy]
      omega
    · have hy := oneAtATime (X:=y) hk (by rw [f.size,t.size];simp [Z])
      omega

theorem lower (hk : 2 ≤ k) (h : Covers k B m) :
    ((2^k : Nat) : Int) + bonus k + 5 ≤ 5*(m : Int) := by
  obtain ⟨x,v,t,c⟩ := h
  have a : num k packed ≤ total k v :=
    num_mono (fun w e pw => ⟨pw,c w e⟩)
  have b := (bounded hk t).1
  have e := packSize k hk
  have p : 4 ≤ (2:Nat)^k := Nat.pow_le_pow_right (by decide : (2:Nat)>0) hk
  have hb : -1 ≤ bonus k := by
    simp only [bonus,corr]
    repeat' split <;> omega
  omega
end Edits.Packing
#print axioms Edits.Packing.lower

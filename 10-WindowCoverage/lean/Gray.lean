import Model
namespace Edits

def Box (p : W) (d : Nat) (s : W) : PredW :=
  fun x => ∃ v : W, v.length = d ∧ x = p ++ v ++ s

def tip : Nat → W
  | 0 => []
  | d+1 => true :: Z d

@[simp] theorem tip_len (d : Nat) : (tip d).length = d := by
  cases d <;> simp [tip,Z]

theorem splitBox (p s : W) (d : Nat) (x : W) (h : Box p (d+1) s x) :
    Box (p++[false]) d s x ∨ Box (p++[true]) d s x := by
  obtain ⟨v,e,rfl⟩ := h
  cases v with
  | nil => simp at e
  | cons b v =>
    cases b
    · exact .inl ⟨v,by simpa using e,by simp⟩
    · exact .inr ⟨v,by simpa using e,by simp⟩

theorem gray (B : Nat) (p s : W) (d : Nat)
    (ok : ∀ v : W, v.length = d → Legal B (p++v++s)) :
    Tour B (p ++ Z d ++ s) (p ++ tip d ++ s) (2^d - 1) (Box p d s) := by
  induction d generalizing p with
  | zero =>
    apply Tour.stay (ok [] rfl)
    rintro x ⟨v,h,rfl⟩
    have e : v = [] := List.length_eq_zero_iff.mp h
    subst v
    rfl
  | succ d ih =>
    have sub (b : Bool) (v : W) (len : v.length = d) :
        Legal B (p ++ [b] ++ v ++ s) := by
      simpa using ok (b::v) (by simp [len])
    have lo := ih (p++[false]) (sub false)
    have hi := (ih (p++[true]) (sub true)).back
    have step := Tour.step (sub false (tip d) (tip_len d))
      (sub true (tip d) (tip_len d)) ⟨p,tip d ++ s,false,by simp,by simp⟩
    have a := (lo.join (r:=Box (p++[false]) d s) step (fun _ h => .inl h)).join hi
      (splitBox p s d)
    have pow : 1 ≤ (2:Nat)^d := Nat.two_pow_pos _
    rw [show 2^(d+1)-1 = 2^d-1+1+(2^d-1) by rw [Nat.pow_succ]; omega]
    simpa only [tip, Z, List.replicate_succ, List.append_assoc, List.singleton_append] using a

theorem grayCycle (B : Nat) (p s : W) (d : Nat)
    (ok : ∀ v : W, v.length = d → Legal B (p++v++s)) :
    Loop B (p ++ Z d ++ s) (2^d) (Box p d s) := by
  have g := gray B p s d ok
  cases d with
  | zero => exact g.relax (by decide) (fun _ h => h)
  | succ d =>
    have e := Tour.step (ok (tip (d+1)) (tip_len _)) (ok (Z (d+1)) (by simp [Z]))
      ⟨p,Z d ++ s,true,by simp [tip],by simp [Z,List.replicate_succ]⟩
    have pow : 1 ≤ (2:Nat)^(d+1) := Nat.two_pow_pos _
    exact (g.join (r:=Box p (d+1) s) e (fun _ h => .inl h)).relax (by omega) (fun _ h => h)

-- Split at the first one, retaining the full zero prefix.
theorem first (w : W) : w = Z w.length ∨ ∃ i u, w = Z i ++ true :: u := by
  induction w with
  | nil => exact .inl rfl
  | cons b w ih =>
    cases b
    · rcases ih with e|⟨i,u,e⟩
      · exact .inl (congrArg (List.cons false) e)
      · exact .inr ⟨i+1,u,congrArg (List.cons false) e⟩
    · exact .inr ⟨0,w,rfl⟩

theorem last (w : W) : w = Z w.length ∨ ∃ i u, w = u ++ [true] ++ Z i := by
  rcases first w.reverse with e|⟨i,u,e⟩
  · exact .inl (by simpa [Z] using congrArg List.reverse e)
  · exact .inr ⟨i,u.reverse,by simpa [Z] using congrArg List.reverse e⟩

theorem zeroRead (x : W) (k : Nat) : Reads x (Z k) :=
  .inr ⟨k,x,rfl⟩

-- One-window comparison, with one further cell kept zero.
theorem boxRead (d : Nat) (w : W) (hw : w.length = d+2) :
    ∃ x, Box [true] d [true,false] x ∧ Reads x w := by
  rcases first w with e|⟨a,u,eq⟩
  · exact ⟨_,⟨Z d,by simp [Z],rfl⟩,e.symm ▸ zeroRead _ _⟩
  cases a with
  | succ a =>
    subst w
    simp [Z] at hw
    exact ⟨_,⟨u++Z a,by simp [Z];omega,rfl⟩,.inr ⟨a+1, Z a++[true,false],by simp⟩⟩
  | zero =>
    change w = true :: u at eq
    subst w
    simp at hw
    rcases last u with e|⟨b,v,ev⟩
    · refine ⟨_,⟨Z d,by simp [Z],rfl⟩,.inl ⟨d+1,d,[],?_⟩⟩
      rw [e]
      have h : u.length = d+1 := by omega
      rw [h,show d+1 = ([true] ++ Z d).length by simp [Z]]
      rw [List.drop_append, List.drop_length]
      simp [Z,List.replicate_succ]
    · subst u
      simp [Z] at hw
      cases b with
      | zero =>
        exact ⟨_,⟨v,by omega,rfl⟩,.inl ⟨0,0,[false],by simp [Z]⟩⟩
      | succ b =>
        refine ⟨_,⟨Z b ++ true :: v,by simp [Z];omega,rfl⟩,.inl ⟨b+1,b,[],?_⟩⟩
        have h : ([true]++Z b).length = b+1 := by simp [Z]
        rw [← List.append_assoc [true] (Z b), List.append_assoc ([true]++Z b),
          List.drop_append, h, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega)]
        simp [Z,List.replicate_succ]

theorem single (k B : Nat) (hk : 2 ≤ k) (hb : k ≤ B) :
    ∃ m, Covers k B m ∧ m ≤ 1 + 2^(k-2) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  have ok (v : W) (e : v.length = d) : Legal B ([true]++v++[true,false]) :=
    legalBlank (by simp [e];omega) (by simp)
  have s := write (ok (Z d) (by simp [Z]))
  have a : Tour B (Z (d+2+1)) ([true] ++ Z d ++ [true,false]) 2 VoidW := by
    simpa [Z,List.count_replicate, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using s
  have t := a.join (r:=Box [true] d [true,false]) (gray _ _ _ d ok) (fun _ h => .inr h)
  obtain ⟨m,V,T,c,h⟩ := t
  refine ⟨m, ⟨_,V,T,?_⟩, ?_⟩
  · intro w hw
    obtain ⟨x,e,r⟩ := boxRead d w hw
    exact ⟨x,h x e,r⟩
  · rw [Nat.add_sub_cancel]
    have := Nat.two_pow_pos d
    omega
end Edits

import States
namespace Edits
open Alignment Phase

def rightSpec (p s : W) (d : Nat) (q : Phase) (g : S → S) (l : S) : PredW :=
  fun x => ∃ v : W, v.length = d ∧ x = p++v.reverse++s ∧
    G l (g (read .right q (v++p.reverse))) = true

def rc (q : Phase) (d : Nat) : Nat :=
  match q with
  | done => 0
  | start => 2*d + 2*C2 d
  | _ => 2*d

theorem rightSplit (p s : W) (d : Nat) (q : Phase) (g : S → S) (l : S)
    (x : W) (h : rightSpec p s (d+1) q g l x) :
    rightSpec p (false::s) d (child q false) (fun y => g (edge .right q false y)) l x ∨
    rightSpec p (true::s) d (child q true) (fun y => g (edge .right q true y)) l x := by
  obtain ⟨v,e,rfl,a⟩ := h
  cases v with
  | nil => simp at e
  | cons b v =>
    rw [List.cons_append,read_step] at a
    cases b
    · exact .inl ⟨v, by simpa using e, by simp, a⟩
    · exact .inr ⟨v, by simpa using e, by simp, a⟩

theorem rightWalk (B : Nat) (p s : W) (d : Nat) (q : Phase) (g : S → S) (l : S)
    (len : p.length+d+s.length ≤ B+1) (safe : false ∈ p) :
    ∃ c, Loop B (p++Z d++s) c (rightSpec p s d q g l) ∧
      5*c ≤ rm l g q * 2^d + 5*rc q d := by
  induction d generalizing q g s with
  | zero =>
    refine ⟨0,Tour.stay (legalBlank (by simp [Z];omega) (by simp [safe])) ?_,Nat.zero_le _⟩
    rintro x ⟨v,h,rfl,_⟩
    have e := List.length_eq_zero_iff.mp h
    subst v
    rfl
  | succ d ih =>
    have ok (v : W) (h : v.length = d+1) : Legal B (p++v++s) :=
      legalBlank (by simp [h];omega) (by simp [safe])
    by_cases e : q = done
    · subst q
      by_cases a : G l (g S.A) = true
      · refine ⟨2^(d+1),(grayCycle B p s _ ok).relax (Nat.le_refl _) ?_,?_⟩
        · rintro x ⟨v,h,rfl,_⟩
          exact ⟨v.reverse,by simp [h],rfl⟩
        · simp [rm,mass,a,rc]
      · refine ⟨0,Tour.stay (ok _ (by simp [Z])) ?_,Nat.zero_le _⟩
        rintro x ⟨v,h,rfl,hh⟩
        exact (a hh).elim
    have sub (b : Bool) := ih (b::s) (child q b) (fun y => g (edge .right q b y))
      (by simp;omega)
    obtain ⟨u,lo,hu⟩ := sub false
    obtain ⟨v,hi,hv⟩ := sub true
    have ok' (b : Bool) : Legal B (p++Z d++b::s) :=
      legalBlank (by simp [Z];omega) (by simp [safe])
    have a := Tour.step (ok' false) (ok' true) ⟨p++Z d,s,false,rfl,rfl⟩
    have t := lo.join (a.wrap hi) (rightSplit p s d q g l)
    have fix : p++Z (d+1)++s = p++Z d++false::s := by simp [Z,List.replicate_succ']
    rw [fix]
    refine ⟨_,t,?_⟩
    have m := cost_split (w:=2) hu hv
      (c:=rm l g q) (mass_step .right q (fun x => if G l (g x) then 1 else 0))
    have r : rc (child q false) d + rc (child q true) d + 2 = rc q (d+1) := by
      cases q <;> simp [child,rc,C2] at * <;> omega
    rw [r] at m
    omega

def leftSpec (p : W) (d : Nat) (q : Phase) (g : S → S) : PredW :=
  fun x => ∃ v : W, v.length = d ∧ x = p++v++[true] ∧ false ∈ x ∧
    G (g (read .left q (v++[true]))) (read .right start (v.reverse++p.reverse)) = true

def lc (n : Nat) (q : Phase) (d : Nat) : Nat :=
  match q with
  | done => 2*n+2*d+2*C2 d
  | start => 2*n*(1+d+C2 d)+2*C3 d+2*C4 d
  | _ => 2*n*(d+1)+2*C2 d+2*C3 d

theorem leftSplit (p : W) (d : Nat) (q : Phase) (g : S → S)
    (x : W) (h : leftSpec p (d+1) q g x) :
    leftSpec (p++[false]) d (child q false) (fun y => g (edge .left q false y)) x ∨
    leftSpec (p++[true]) d (child q true) (fun y => g (edge .left q true y)) x := by
  obtain ⟨v,e,rfl,z,a⟩ := h
  cases v with
  | nil => simp at e
  | cons b v =>
    rw [List.cons_append,read_step] at a
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at a
    cases b
    · exact .inl ⟨v, by simpa using e, by simp, z, by simpa using a⟩
    · exact .inr ⟨v, by simpa using e, by simp, z, by simpa using a⟩

theorem lc_next (n d : Nat) (q : Phase) (e : q ≠ done) :
    lc n (child q false) d + lc n (child q true) d = lc n q (d+1) := by
  cases q <;> simp [child,lc,C2,C3,C4,Nat.mul_add] at * <;> omega

theorem leftWalk (B n : Nat) (p : W) (d : Nat) (q : Phase) (g : S → S)
    (len : p.length+d+1 = n) (cap : n ≤ B+1) (safe : q=start ∨ false ∈ p) :
    ∃ c, Loop B (Z n) c (leftSpec p d q g) ∧
      25*c ≤ lm g q * 2^d + 25*lc n q d := by
  induction d generalizing p q g with
  | zero =>
    by_cases z : false ∈ p++[true]
    · have h : (p++[true]).length = n := by simp;omega
      have w := direct (legalBlank (Nat.le_trans (Nat.le_of_eq h) cap) z) h
      refine ⟨_,w.relax (Nat.le_refl _) ?_,?_⟩
      · rintro x ⟨v,a,rfl,_⟩
        have := List.length_eq_zero_iff.mp a
        subst v
        simp
      · cases q <;> simp [lc,C2,C3,C4] <;> omega
    · refine ⟨0,Tour.stay (legalZero _ _) ?_,Nat.zero_le _⟩
      rintro x ⟨v,a,rfl,b,_⟩
      have := List.length_eq_zero_iff.mp a
      subst v
      simp at z b
      contradiction
  | succ d ih =>
    by_cases e : q = done
    · subst q
      have z : false ∈ p := safe.resolve_left (by decide)
      obtain ⟨c,t,h⟩ := rightWalk B p [true] (d+1) start id (g S.A) (by simp;omega) z
      have hl : (p++Z (d+1)++[true]).length = n := by simp [Z];omega
      have w := write (legalBlank (Nat.le_trans (Nat.le_of_eq hl) cap) (by simp [z]))
      rw [hl] at w
      have le := List.count_le_length (l:=p++Z (d+1)++[true]) (a:=true)
      rw [hl] at le
      refine ⟨_,(w.wrap t).relax (Nat.le_refl _) ?_,?_⟩
      · rintro x ⟨v,a,rfl,_,b⟩
        exact ⟨v.reverse,by simp [a],by simp,b⟩
      · simp only [lm,mass,lc,rc,Nat.mul_assoc] at *
        omega
    have sub (b : Bool) := ih (p++[b]) (child q b) (fun y => g (edge .left q b y))
      (by simp;omega) (by rcases safe with rfl|z
                          · cases b <;> simp [child]
                          · simp [z])
    obtain ⟨u,lo,hu⟩ := sub false
    obtain ⟨v,hi,hv⟩ := sub true
    refine ⟨_,lo.join hi (leftSplit p d q g),?_⟩
    have m := cost_split (w:=0) hu hv
      (c:=lm g q) (mass_step .left q (fun x => rm (g x) id start))
    rw [lc_next n d q e] at m
    exact m

def selected (k : Nat) := leftSpec [true] (k-1) start id

theorem selectedWalk (k B : Nat) (hk : 2 ≤ k) (hb : k ≤ B) :
    ∃ c, Loop B (Z (k+1)) c (selected k) ∧ 5*c ≤ 2^k + 5*lc (k+1) start (k-1) := by
  obtain ⟨c,h,e⟩ := leftWalk B (k+1) [true] (k-1) start id (by simp;omega) (by omega) (.inl rfl)
  rw [rootMass] at e
  have r : 2^k = 2^(k-1)*2 := by rw [←Nat.pow_succ,show (k-1).succ = k by omega]
  exact ⟨c,h,by omega⟩
end Edits

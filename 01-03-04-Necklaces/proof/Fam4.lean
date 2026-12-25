import Edges4
/-! Statement and tactics for the word families. All arithmetic is closed by `omega`. -/
open DD Flux
open DD.Blocks (tag tagStream Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z}

/-- Clear the bit just before the last 1 (used when the word ends in 11). -/
def clr2 : Z → Z
  | [z,o] => if o = 3 then [z+1,2] else [z,o-3,1,2]
  | z::o::s => z::o::clr2 s
  | s => s

/-- One chain step `p → x`, then the cut `x – y`. -/
structure FamG (c : Z → Z) (k : Nat) (hn : 0<n) (p x y : Z) : Prop where
  lo : Saf hn x
  hi : Saf hn y
  low : c y = x
  top : k ≤ lastO 0 y
  add : OrbAdj hn (zw n p) (zw n x)
  even : odds x % 2 = 0
  up : odds y = odds x + 1
  floor : 3 ≤ odds x
  roof : odds y + 3 ≤ n

abbrev Fam (hn : 0<n) (p x y : Z) : Prop := FamG clr 2 hn p x y

theorem Fam.cast {p x y p' x' y' : Z} (f : Fam hn p x y) (a : p = p') (b : x = x') (c : y = y') : Fam hn p' x' y' := by
  subst a b c; exact f

/-- (index of the 1, zeros, ones, ones before) of every zero run -/
def tens4 : Nat → Nat → Z → List (Nat × Nat × Nat × Nat)
  | p, w, z::o::s => (p,z,o,w) :: tens4 (p+z+o) (w+o) s
  | _, _, _ => []

structure RunAt (x : W) (p z o w : Nat) : Prop where
  one : x p = true
  zero : ∀ j, 1≤j → j≤z → x (p+j) = false
  ones : ∀ j, z<j → j≤z+o → x (p+j) = true
  stop : x (p+z+o+1) = false
  par : DD.P x p = decide (w%2=1)

theorem par_run {x : W} {p : Nat} (z : Nat) (h : ∀ j, j<z → x (p+j) = false) : DD.P x (p+z) = DD.P x p := by
  induction z with
  | zero => rfl
  | succ z ih => rw [←Nat.add_assoc,DD.P,ih (fun j l => h j (by omega)),h z (by omega)]; simp
theorem par_ones {x : W} {p : Nat} (o : Nat) (h : ∀ j, j<o → x (p+j) = true) :
    DD.P x (p+o) = (DD.P x p ^^ decide (o%2=1)) := by
  induction o with
  | zero => simp
  | succ o ih =>
    rw [←Nat.add_assoc,DD.P,ih (fun j l => h j (by omega)),h o (by omega)]
    have : o%2=0 ∨ o%2=1 := by omega
    rcases this with q|q
    · have : (o+1)%2=1 := by omega
      cases DD.P x p <;> simp [q,this]
    · have : (o+1)%2=0 := by omega
      cases DD.P x p <;> simp [q,this]

theorem runs_at (x : W) : ∀ (s : Z) (p w : Nat), Opus03.Order.Pos s → s.length%2=0 → x p = true →
    (∀ j, j<(spell s).length → x (p+1+j) = (spell s).getD j false) → x (p+1+(spell s).length) = false →
    DD.P x p = decide (w%2=1) → ∀ a z o b, (a,z,o,b) ∈ tens4 p w s → RunAt x a z o b
  | [], _, _, _, _, _, _, _, _ => by simp [tens4]
  | [z], _, _, _, e, _, _, _, _ => by simp at e
  | z::o::s, p, w, h, e, x1, l, st, pr => by
    have z0 := h z (by simp)
    have o0 := h o (by simp)
    have hs : Opus03.Order.Pos s := fun k m => h k (by simp [m])
    have es : s.length%2=0 := by simp at e; omega
    have sl : (spell (z::o::s)).length = z+o+(spell s).length := by simp [spell]; omega
    rw [sl] at l st
    have lz : ∀ j, j<z → x (p+1+j) = false := by
      intro j q; rw [l j (by omega),spell,List.append_assoc,List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using q)]; simp [q]
    have lo : ∀ j, j<o → x (p+1+z+j) = true := by
      intro j q
      rw [show p+1+z+j=p+1+(z+j) by omega,l _ (by omega),spell,List.append_assoc,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp),List.getElem?_append_left (by simp; omega)]
      simp [q]
    have ls : ∀ j, j<(spell s).length → x (p+z+o+1+j) = (spell s).getD j false := by
      intro j q
      rw [show p+z+o+1+j=p+1+(z+o+j) by omega,l _ (by omega),spell,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp <;> omega),List.getD_eq_getElem?_getD]
      congr 2; simp
    have st' : x (p+z+o+1+(spell s).length) = false := by
      rw [show p+z+o+1+(spell s).length = p+1+(z+o+(spell s).length) by omega]; exact st
    intro a z' o' b m
    rw [tens4,List.mem_cons] at m
    rcases m with m|m
    · simp only [Prod.mk.injEq] at m
      obtain ⟨rfl,rfl,rfl,rfl⟩ := m
      refine ⟨x1,fun j j1 j2 => ?_,fun j j1 j2 => ?_,?_,pr⟩
      · have := lz (j-1) (by omega); rwa [show a+1+(j-1)=a+j by omega] at this
      · have := lo (j-z'-1) (by omega); rwa [show a+1+z'+(j-z'-1)=a+j by omega] at this
      · by_cases q : (spell s).length=0
        · rw [q] at st'; exact st'
        · have := ls 0 (by omega)
          rw [Nat.add_zero] at this
          rw [this]
          match s, hs, es, q with
          | y::r::t, hs, _, _ =>
            have := hs y (by simp)
            obtain ⟨y,rfl⟩ : ∃ k, y=k+1 := ⟨y-1,by omega⟩
            simp [spell,List.replicate_succ]
          | [_], _, es, _ => simp at es
          | [], _, _, q => simp [spell] at q
    · refine runs_at x s (p+z+o) (w+o) hs es ?_ ls st' ?_ a z' o' b m
      · have := lo (o-1) (by omega); rwa [show p+1+z+(o-1)=p+z+o by omega] at this
      · have p1 : DD.P x (p+1) = !(DD.P x p) := by rw [DD.P,x1]; simp
        have p2 := par_run (p:=p+1) z lz
        have p3 := par_ones (p:=p+1+z) (o-1) (fun j q => lo j (by omega))
        rw [show p+1+z+(o-1)=p+z+o by omega,p2,p1,pr] at p3
        rw [p3]
        have : w%2=0 ∨ w%2=1 := by omega
        have : o%2=0 ∨ o%2=1 := by omega
        rcases ‹w%2=0 ∨ w%2=1› with q|q <;> rcases this with r|r
        · simp [q,show (w+o)%2=0 by omega,show (o-1)%2=1 by omega]
        · simp [q,show (w+o)%2=1 by omega,show (o-1)%2=0 by omega]
        · simp [q,show (w+o)%2=1 by omega,show (o-1)%2=1 by omega]
        · simp [q,show (w+o)%2=0 by omega,show (o-1)%2=0 by omega]

theorem runs_of (hn : 0<n) (h : Valid n X) {a z o b : Nat} (m : (a,z,o,b) ∈ tens4 0 0 X) :
    RunAt (strm hn (tagL X)) a z o b := by
  have sl : (spell X).length = n := by rw [spell_length,h.sum]
  have e : R (strm hn (tagL X)) 1 = stream hn (zw n X) := by
    rw [zw_tag hn h,tagStream hn (strmPer hn _)]
  have at1 : ∀ j, j<n → strm hn (tagL X) (0+1+j) = (spell X).getD j false := by
    intro j q
    have := congrFun e j
    rw [R] at this
    rw [Nat.zero_add,this]; simp [stream,zw,RunWords.toWord,Nat.mod_eq_of_lt q]
  refine runs_at _ X 0 0 h.pos h.even ?_ (by rwa [sl]) ?_ (by simp [DD.P]) a z o b m
  · obtain ⟨U,_,t,_⟩ := h.tag; rw [t]; simp [strm,stream,RunWords.toWord]
  · rw [sl,show 0+1+n=n+1 by omega,(strmPer hn (tagL X)).atAdd]
    have := at1 0 hn
    rw [Nat.zero_add,Nat.add_zero] at this
    rw [this]
    have h2 := h.even
    match X, h with
    | z::o::s, h =>
      have := h.pos z (by simp)
      obtain ⟨z,rfl⟩ : ∃ k, z=k+1 := ⟨z-1,by omega⟩
      simp [spell,List.replicate_succ]
    | [_], h => have := h.even; simp at this
    | [], h => exact absurd rfl h.ne

theorem tens_sub : ∀ (s : Z) (p w a z : Nat), (a,z) ∈ tens p s → ∃ o b, (a,z,o,b) ∈ tens4 p w s
  | [], _, _, _, _, h => by simp [tens] at h
  | [_], _, _, _, _, h => by simp [tens] at h
  | z::o::s, p, w, a, y, h => by
    rw [tens,List.mem_cons] at h
    rcases h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨o,w,by simp [tens4]⟩
    · obtain ⟨o',b,m⟩ := tens_sub s _ (w+o) a y h; exact ⟨o',b,by simp [tens4,m]⟩

/-- equal blocks have equal first ones-runs, unless the block ends first -/
theorem echo_ones {x : W} {p q z o o' w w' d : Nat} (a : RunAt x p z o w) (b : RunAt x q z o' w')
    (e : ∀ j, j<d-1 → x (p+j) = x (q+j)) : (o<o' → d≤z+o+2) ∧ (o'<o → d≤z+o'+2) := by
  constructor <;> intro l <;> apply Nat.le_of_not_lt <;> intro g
  · have := e (z+o+1) (by omega)
    rw [b.ones _ (by omega) (by omega),show p+(z+o+1)=p+z+o+1 by omega,a.stop] at this; contradiction
  · have := e (z+o'+1) (by omega)
    rw [a.ones _ (by omega) (by omega),show q+(z+o'+1)=q+z+o'+1 by omega,b.stop] at this; contradiction

/-- the two obligations of one word: canonical, and outside all zones -/
theorem saf_of (hn : 0<n) (n17 : 17≤n) (h : Valid n X) (few : X.length < 14)
    (c : ∀ t, t < X.length/2 → better false 0 X (rt t X)) 
    (reg : ∀ d z z', 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (d,z) ∈ tens 0 X → (2*d,z') ∈ tens 0 X →
      (z=z' ∨ (d≤z+2 ∧ d≤z'+2)) → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) →
      (n=3*d → EqP (R (strm hn (tagL X)) d) (R (strm hn (tagL X)) (2*d)) (d-1) ∧
        (EqP (strm hn (tagL X)) (R (strm hn (tagL X)) d) (d-1) ∨ P (strm hn (tagL X)) d=false)) → False)
    (spec : ∀ d z z' z'', 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (0,z) ∈ tens 0 X → (d,z') ∈ tens 0 X →
      (2*d,z'') ∈ tens 0 X → z+1=d → z'+3=d → d≤z''+2 → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) → False)
    (three : (0,2) ∈ tens 0 X → (4,1) ∈ tens 0 X → 6 ∈ (tens 0 X).map Prod.fst →
      9 ∈ (tens 0 X).map Prod.fst → False) : Saf hn X :=
  ⟨h,safe_of hn n17 h (big_of hn h c) few reg spec three⟩

/-- the same with the letter conditions at `n = 3d` turned into arithmetic -/
theorem saf_of' (hn : 0<n) (n17 : 17≤n) (h : Valid n X) (few : X.length < 14)
    (c : ∀ t, t < X.length/2 → better false 0 X (rt t X))
    (reg : ∀ d z z' o o' w w' z1 o1, 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (0,z1,o1,0) ∈ tens4 0 0 X → 
      (d,z,o,w) ∈ tens4 0 0 X → (2*d,z',o',w') ∈ tens4 0 0 X →
      (z=z' ∨ (d≤z+2 ∧ d≤z'+2)) → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) →
      (n=3*d → z=z' → (o<o' → d≤z+o+2) ∧ (o'<o → d≤z+o'+2)) →
      (n=3*d → w%2=0 ∨ (z1=z → (o1<o → d≤z+o1+2) ∧ (o<o1 → d≤z+o+2))) → False)
    (spec : ∀ d z z' z'', 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (0,z) ∈ tens 0 X → (d,z') ∈ tens 0 X →
      (2*d,z'') ∈ tens 0 X → z+1=d → z'+3=d → d≤z''+2 → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) → False)
    (three : (0,2) ∈ tens 0 X → (4,1) ∈ tens 0 X → 6 ∈ (tens 0 X).map Prod.fst →
      9 ∈ (tens 0 X).map Prod.fst → False) : Saf hn X := by
  refine saf_of hn n17 h few c ?_ spec three
  intro d z z' d5 odd nd a1 a2 near four letters
  obtain ⟨o,w,m1⟩ := tens_sub X 0 0 _ _ a1
  obtain ⟨o',w',m2⟩ := tens_sub X 0 0 _ _ a2
  obtain ⟨z1,o1,m0⟩ : ∃ z1 o1, (0,z1,o1,0) ∈ tens4 0 0 X := by
    match X, h with
    | z::o::s, h => exact ⟨z,o,by simp [tens4]⟩
    | [_], h => have := h.even; simp at this
    | [], h => exact absurd rfl h.ne
  have r0 := runs_of hn h m0
  have r1 := runs_of hn h m1
  have r2 := runs_of hn h m2
  refine reg d z z' o o' w w' z1 o1 d5 odd nd m0 m1 m2 near four ?_ ?_
  · rintro e rfl; exact echo_ones r1 r2 (fun j q => (letters e).1 j q)
  · intro e
    rcases (letters e).2 with f|f
    · right; rintro rfl
      exact echo_ones r0 r1 (fun j q => by rw [Nat.zero_add]; exact f j q)
    · left; have := r1.par; rw [f] at this; simp at this; omega

macro "val4" : tactic => `(tactic| exact ⟨by
    simp only [Opus03.Order.Pos,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega,
  by simp, by simp, by simp only [List.sum_cons,List.sum_nil]; omega⟩)

macro "tens_t" : tactic => `(tactic| (
  simp only [tens,tens4,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false,List.map_cons,List.map_nil] at *; omega))

macro "can4" : tactic => `(tactic| (
  simp [rt,better,Opus03.loop] <;> omega))

macro "sum4" : tactic => `(tactic| (simp only [List.sum_cons,List.sum_nil]; omega))
macro "low4'" : tactic => `(tactic| (
  simp only [clr2] <;> (first | done | rfl | (split <;> simp <;> omega) | (simp <;> omega))))
macro "low4" : tactic => `(tactic| (
  simp only [clr,mLo,mHi] <;> (first | done | rfl | (split <;> simp <;> omega) | (simp <;> omega))))
macro "shape4" : tactic => `(tactic| (
  simp [rt,shape,bump] <;> omega))
end Board4

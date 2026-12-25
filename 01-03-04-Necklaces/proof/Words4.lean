import RunBridge
import ZoneFacts
import Skeleton
/-! Zero-first run lists: words, weights, canonicity, order, safety, one-bit additions. -/
open DD Flux
open DD.Blocks (tag tagStream)
open Opus03 (Valid strm tagL better rotL)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z}

theorem spell_run : ∀ X : Z, spell X = Opus03.Order.runWord false X
  | [] => rfl
  | [z] => by simp [spell,Opus03.Order.runWord]
  | z::o::s => by rw [spell,spell_run s]; simp [Opus03.Order.runWord]

/-- sum of the ones-runs -/
def odds : Z → Nat
  | _::o::s => o + odds s
  | _ => 0

theorem spell_length : ∀ X : Z, (spell X).length = X.sum
  | [] => rfl
  | [z] => by simp [spell]
  | z::o::s => by simp [spell,spell_length s]
theorem spell_count : ∀ X : Z, (spell X).count true = odds X
  | [] => rfl
  | [z] => by simp [spell,odds,List.count_replicate]
  | z::o::s => by simp [spell,odds,spell_count s,List.count_replicate,List.count_append]

theorem weight_toWord {l : List Bool} (h : l.length = n) : weight (RunWords.toWord n l) = l.count true := by
  have e : (List.finRange n).map (RunWords.toWord n l) = l := by
    apply List.ext_getElem (by simp [h])
    intro i a b
    simp [RunWords.toWord,List.getD_eq_getElem?_getD,b]
  rw [weight,← List.countP_eq_length_filter,List.count,← e,List.countP_map,e]
  congr 1; funext i; simp
theorem weight_zw (h : X.sum = n) : weight (zw n X) = odds X := by
  rw [zw,weight_toWord (by rw [spell_length,h]),spell_count]

theorem strmPer (hn : 0<n) (l : List Bool) : Per (strm hn l) n := DD.periodic hn _

/-- `zw` is the P17 tag of the canonical stream -/
theorem zw_tag (hn : 0<n) (h : Valid n X) : zw n X = tag n (strm hn (tagL X)) := by
  obtain ⟨U,e,t,l⟩ := h.tag
  apply undoStream (hn:=hn)
  rw [tagStream hn (strmPer hn _),t]
  have := Opus03.strm_rot hn [true] U (by simpa [Nat.add_comm] using l)
  rw [show ([true]:List Bool).length = 1 from rfl] at this
  rw [show (true::U) = [true]++U from rfl,←this,zw,spell_run,e]; rfl

theorem zw_inj (hn : 0<n) (hX : Valid n X) (hY : Valid n Y) (e : zw n X = zw n Y) : X = Y := by
  rw [zw_tag hn hX,zw_tag hn hY] at e
  rw [←Opus03.tag_inj hn hX hY,←DD.Blocks.untag hn (strmPer hn (tagL X)),e,
    DD.Blocks.untag hn (strmPer hn (tagL Y))]

/-! ### Canonicity -/
/-- start the list at zero run `t` -/
def rt (t : Nat) (X : Z) : Z := X.drop (2*t) ++ X.take (2*t)

theorem rt_split {X : Z} {t : Nat} : X = X.take (2*t) ++ X.drop (2*t) := (List.take_append_drop _ _).symm

theorem rt_valid (h : Valid n X) (t : Nat) (l : 2*t < X.length) : Valid n (rt t X) := by
  refine ⟨fun a m => h.pos a ?_,?_,?_,?_⟩
  · rcases List.mem_append.mp m with m|m
    · exact List.mem_of_mem_drop m
    · exact List.mem_of_mem_take m
  · intro e; have := congrArg List.length e; simp [rt] at this; omega
  · have := h.even; simp [rt]; omega
  · rw [rt,List.sum_append_nat,Nat.add_comm,←List.sum_append_nat,List.take_append_drop]; exact h.sum

/-- **Canonicity test** in zero-first form -/
theorem big_of (hn : 0<n) (h : Valid n X) (c : ∀ t, t < X.length/2 → better false 0 X (rt t X)) :
    Big (strm hn (tagL X)) := by
  obtain ⟨U,eU,tU,lU⟩ := h.tag
  rw [Opus03.big_strm hn h.tag_length,tU,←Opus03.Order.canon_iff_front_max,←eU]
  have g := Opus03.group_runs _ h.even
  have pw : Opus03.Order.runWord false X = Opus03.Order.pairWord (Opus03.group X) := by
    rw [Opus03.Order.pairWord,g]
  have pp : Opus03.Order.PosP (Opus03.group X) := Opus03.posP_of _ (by rw [g]; exact h.pos)
  rw [pw,Opus03.Order.canon_iff_pairs pp]
  intro A B e
  have eX : X = Opus03.Order.pairRuns A ++ Opus03.Order.pairRuns B := by
    rw [←Opus03.pairRuns_append,←e,g]
  have lA := Opus03.pairRuns_length A
  have lB := Opus03.pairRuns_length B
  rw [Opus03.Order.pairCmp,g,Opus03.pairRuns_append]
  by_cases b0 : B = []
  · subst b0; simp [Opus03.Order.pairRuns] at eX ⊢; rw [←eX]
    have := (Opus03.Order.pairCmp_correct pp pp)
    have r : Opus03.Order.runCmpNaive false false X X = .eq := Opus03.naive_self X _ _
    rw [Opus03.Order.naive_correct _ _ _ _ h.pos h.pos rfl] at r
    rw [r]; decide
  have eY : Opus03.Order.pairRuns B ++ Opus03.Order.pairRuns A = rt A.length X := by
    rw [rt,←lA]; conv => rhs; rw [eX]
    simp
  have lt : 2*A.length < X.length := by
    have := List.length_pos_iff.mpr b0
    rw [eX,List.length_append]; omega
  have vt := rt_valid h A.length lt
  rw [eY,←Opus03.Order.naive_correct _ _ _ _ h.pos vt.pos (by rw [h.sum,vt.sum]),←Opus03.tag_cmp h vt]
  have hc : A.length < X.length/2 := by have := h.even; omega
  exact (Opus03.strm_leG hn vt.tag_length h.tag_length).1 ((Opus03.better_iff hn h vt).1 (c _ hc))

/-! ### Safety -/
/-- `[z₁,o₁,…,z_k,o_k]` as the pairs `(c,z₁),(o₁,z₂),…` -/
def cyc : Nat → Z → List (Nat × Nat)
  | c, z::o::s => (c,z) :: cyc o s
  | _, _ => []
def lastO : Nat → Z → Nat
  | _, _::o::s => lastO o s
  | c, _ => c
theorem cyc_length : ∀ (X : Z) (c : Nat), (cyc c X).length = X.length/2
  | [], c => rfl
  | [z], c => by simp [cyc]
  | z::o::s, c => by simp only [cyc,List.length_cons,cyc_length s]; omega
theorem lastO_pos : ∀ (X : Z) (c : Nat), Opus03.Order.Pos X → 0 < c → 0 < lastO c X
  | [], c, _, h => h
  | [z], c, _, h => h
  | z::o::s, c, h, _ => lastO_pos s o (fun k m => h k (by simp [m])) (h o (by simp))
theorem cyc_word : ∀ (X : Z) (c : Nat), Opus03.Order.Pos X → X.length % 2 = 0 → 0 < c →
    RunWords.word (cyc c X) ++ List.replicate (lastO c X - 1) true ++ [true] =
      List.replicate c true ++ spell X
  | [], c, _, _, h => by
    simp only [cyc,lastO,spell,RunWords.word,List.flatMap_nil,List.nil_append,List.append_nil]
    rw [←List.replicate_succ',show c-1+1=c by omega]
  | [z], c, _, e, _ => by simp at e
  | z::o::s, c, h, e, _ => by
    have := cyc_word s o (fun k m => h k (by simp [m])) (by simp at e; omega) (h o (by simp))
    rw [cyc,lastO,RunWords.word_cons,spell,RunWords.block]
    simp only [List.append_assoc] at this ⊢
    rw [this]
theorem cyc_tag (h : Valid n X) :
    RunWords.word (cyc 1 X) ++ List.replicate (lastO 1 X - 1) true = tagL X := by
  have e := cyc_word X 1 h.pos h.even (by omega)
  obtain ⟨U,eU,tU,_⟩ := h.tag
  rw [spell_run,eU] at e
  rw [tU]
  have := congrArg List.dropLast e
  rw [List.dropLast_concat] at this
  rw [this]
  change ((true::U)++[true]).dropLast = _
  exact List.dropLast_concat
theorem cyc_pos : ∀ (X : Z) (c : Nat), Opus03.Order.Pos X → 0 < c → ∀ p ∈ cyc c X, 0<p.1 ∧ 0<p.2
  | [], c, _, _ => by simp [cyc]
  | [z], c, _, _ => by simp [cyc]
  | z::o::s, c, h, l => by
    intro p m
    rw [cyc] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨l,h z (by simp)⟩
    · exact cyc_pos s o (fun k m => h k (by simp [m])) (h o (by simp)) p m

/-- (position of the 1, length) of every zero run; `p` is the index of the first 1 -/
def tens : Nat → Z → List (Nat × Nat)
  | p, z::o::s => (p,z) :: tens (p+z+o) s
  | _, _ => []
theorem at_tens : ∀ (X : Z) (c p i u : Nat), Opus03.Order.Pos X → 0 < c → c ≤ p+1 →
    Opus01.At (cyc c X) i u → (i+(p+1-c),u) ∈ tens p X
  | [], c, p, i, u, _, _, _, h => absurd h Opus01.at_nil
  | [z], c, p, i, u, _, _, _, h => absurd h Opus01.at_nil
  | z::o::s, c, p, i, u, h, c0, cp, a => by
    have hs : Opus03.Order.Pos s := fun k m => h k (by simp [m])
    have o0 := h o (by simp)
    rw [cyc,Opus01.at_cons (cyc_pos s o hs o0)] at a
    rw [tens,List.mem_cons]
    rcases a with ⟨rfl,g⟩|⟨g,a⟩
    · left; rw [show i+(p+1-c)=p by omega]
    · right
      have := at_tens s o (p+z+o) _ u hs o0 (by omega) a
      rwa [show i-(c+z)+(p+z+o+1-o)=i+(p+1-c) by omega] at this

theorem form (h : Valid n X) : Opus01.RunForm n (cyc 1 X) (lastO 1 X - 1) := by
  refine ⟨?_,cyc_pos X 1 h.pos (by omega),?_⟩
  · have := congrArg List.length (cyc_tag h)
    rw [h.tag_length,List.length_append,RunWords.runs_length] at this
    simpa using this.symm
  · intro e
    have := cyc_length X 1; rw [e] at this
    have h1 := h.even; have h2 := List.length_pos_iff.mpr h.ne
    simp at this; omega
theorem stream_runS (hn : 0<n) (h : Valid n X) :
    Opus01.runS n (cyc 1 X) (lastO 1 X - 1) = strm hn (tagL X) := by
  unfold Opus01.runS loop strm
  rw [cyc_tag h]; rfl

/-- **Safety test.** Linear arithmetic about positions and lengths of zero runs; the letter agreement is only
offered when `n = 3d`. -/
theorem safe_of (hn : 0<n) (n17 : 17≤n) (h : Valid n X) (b : Big (strm hn (tagL X))) (few : X.length < 14)
    (reg : ∀ d z z', 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (d,z) ∈ tens 0 X → (2*d,z') ∈ tens 0 X →
      (z=z' ∨ (d≤z+2 ∧ d≤z'+2)) → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) →
      (n=3*d → EqP (R (strm hn (tagL X)) d) (R (strm hn (tagL X)) (2*d)) (d-1) ∧
        (EqP (strm hn (tagL X)) (R (strm hn (tagL X)) d) (d-1) ∨ P (strm hn (tagL X)) d=false)) → False)
    (spec : ∀ d z z' z'', 5≤d → d%2=1 → (n=3*d ∨ 5*d≤n) → (0,z) ∈ tens 0 X → (d,z') ∈ tens 0 X →
      (2*d,z'') ∈ tens 0 X → z+1=d → z'+3=d → d≤z''+2 → (5*d≤n → 3*d ∈ (tens 0 X).map Prod.fst) → False)
    (three : (0,2) ∈ tens 0 X → (4,1) ∈ tens 0 X → 6 ∈ (tens 0 X).map Prod.fst →
      9 ∈ (tens 0 X).map Prod.fst → False) :
    DD.Blocks.Safe n (strm hn (tagL X)) := by
  have at0 : ∀ {i u}, Opus01.At (cyc 1 X) i u → (i,u) ∈ tens 0 X := fun a => by
    simpa using at_tens X 1 0 _ _ h.pos (by omega) (by omega) a
  have at1 : ∀ {i}, (∃ u, Opus01.At (cyc 1 X) i u) → i ∈ (tens 0 X).map Prod.fst := fun ⟨u,a⟩ =>
    List.mem_map.mpr ⟨_,at0 a,rfl⟩
  have split : ∀ d k, n=d*k → 3≤k → k%2=1 → (n=3*d ∨ 5*d≤n) ∧ (5*d≤n → 0<d → 5≤k) := by
    intro d k e k3 ko
    constructor
    · by_cases q : k=3
      · left; rw [e,q]; omega
      · right; have := Nat.mul_le_mul_left d (show 5≤k by omega); omega
    · intro l d0
      apply Nat.le_of_mul_le_mul_left _ d0; omega
  rw [←stream_runS hn h]
  apply Opus01.safe_runs (form h) (by omega) (by rw [stream_runS hn h]; exact b)
  · intro d k z z' e d5 odd k3 ko a1 a2 near four echo front
    obtain ⟨s1,s2⟩ := split d k e k3 ko
    rw [stream_runS hn h,←Nat.two_mul] at echo
    rw [stream_runS hn h] at front
    refine reg d z z' d5 odd s1 (at0 a1) (by rw [Nat.two_mul]; exact at0 a2) (near.imp_right (by omega)) ?_ (fun _ => ⟨echo,front⟩)
    intro l; have := at1 (four (s2 l (by omega))); rwa [show d+d+d=3*d by omega] at this
  · intro d k z' e d5 odd k3 ko a0 a1 a2 l four
    obtain ⟨s1,s2⟩ := split d k e k3 ko
    refine spec d _ _ z' d5 odd s1 (at0 a0) (at0 a1) (by rw [Nat.two_mul]; exact at0 a2) (by omega) (by omega) (by omega) ?_
    intro l; have := at1 (four (s2 l (by omega))); rwa [show d+d+d=3*d by omega] at this
  · intro k e k5 _ f
    have := Opus01.flat_count k f
    rw [cyc_length] at this; omega
  · exact fun _ a b c d => three (at0 a) (at0 b) (at1 c) (at1 d)
end Board4

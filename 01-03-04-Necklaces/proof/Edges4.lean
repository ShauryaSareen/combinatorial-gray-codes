import Words4
/-! One-bit additions between run lists, and consecutive canonical words in the repaired list. -/
open DD Flux
open DD.Blocks (tag tagStream Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n : Nat} {hn : 0<n} {X Y : Z}

/-! ### Additions -/
theorem spell_append : ∀ (A B : Z), A.length % 2 = 0 → spell (A++B) = spell A ++ spell B
  | [], B, _ => rfl
  | [z], B, h => by simp at h
  | z::o::s, B, h => by
    rw [List.cons_append,List.cons_append,spell,spell,spell_append s B (by simp at h; omega)]; simp

theorem adj_rot {a b : Word n} (i j : Nat) (h : OrbAdj hn (rot hn a i) (rot hn b j)) : OrbAdj hn a b := by
  obtain ⟨p,q,e⟩ := h
  rw [rot_add,rot_add] at e; exact ⟨_,_,e⟩

theorem zw_rt (hn : 0<n) (h : X.sum = n) (ev : X.length % 2 = 0) (t : Nat) :
    ∃ i, zw n (rt t X) = rot hn (zw n X) i := by
  have e1 := spell_append (X.take (2*t)) (X.drop (2*t)) (by rw [List.length_take]; omega)
  rw [List.take_append_drop] at e1
  have e2 := spell_append (X.drop (2*t)) (X.take (2*t)) (by rw [List.length_drop]; omega)
  refine ⟨(spell (X.take (2*t))).length,?_⟩
  rw [zw,zw,rt,e2,e1]
  exact RunWords.rot_swap hn _ _ (by rw [←e1,spell_length,h])

/-- the four shapes of one 0→1 flip inside the first zero run, after empty runs are merged:
`S` interior, `L` at its left end, `R` at its right end, `M` a run of length one -/
inductive Kind | S | L | R | M
def bump : Z → Nat → Z
  | [], _ => []
  | [a], k => [a+k]
  | a::s, k => a :: bump s k
def shape : Kind → Z → Z → Prop
  | .S, z::V, j::o::k::V' => o = 1 ∧ z = j+1+k ∧ V = V'
  | .L, z::V, k::V' => z = k+1 ∧ V' = bump V 1
  | .R, z::o::V, j::o'::V' => z = j+1 ∧ o' = o+1 ∧ V = V'
  | .M, z::o::V, V' => z = 1 ∧ V ≠ [] ∧ V' = bump V (o+1)
  | _, _, _ => False

theorem edge_split {n : Nat} (hn : 0<n) (u r : List Bool) (h : (u++false::r).length = n) :
    OrbAdj hn (RunWords.toWord n (u++false::r)) (RunWords.toWord n (u++true::r)) := by
  refine ⟨0,0,?_⟩
  rw [rot_nil,rot_nil]
  apply RunWords.edge_of_lists hn _ _ h
  refine ⟨u.length,by simp,?_,fun i ne => RunWords.diff_one u r false true i ne⟩
  simp [List.getD_eq_getElem?_getD]

theorem spell_bump : ∀ (V : Z) (k : Nat), V.length % 2 = 0 → V ≠ [] →
    spell (bump V k) = spell V ++ List.replicate k true
  | [], k, _, h => absurd rfl h
  | [z], k, h, _ => by simp at h
  | [z,o], k, _, _ => by simp [bump,spell,List.replicate_append_replicate]
  | [_,_,_], k, h, _ => by simp at h
  | z::o::y::p::s, k, h, _ => by
    have := spell_bump (y::p::s) k (by simp at h ⊢; omega) (by simp)
    have e : bump (z::o::y::p::s) k = z::o::bump (y::p::s) k := by
      rw [bump,bump]
      all_goals simp
    rw [e,spell,this]; conv => rhs; rw [spell]
    simp

theorem spell_zero (z : Nat) : ∀ V : Z, spell (z::V) = List.replicate z false ++ spell (0::V)
  | [] => by simp [spell]
  | o::W => by simp [spell]
theorem spell_bump1 (V : Z) (k : Nat) (o : V.length % 2 = 1) :
    spell (0::bump V k) = spell (0::V) ++ List.replicate k true := by
  cases V with
  | nil => simp at o
  | cons a W =>
    have := spell_bump (0::a::W) k (by simp at o ⊢; omega) (by simp)
    rwa [show bump (0::a::W) k = 0::bump (a::W) k from by rw [bump]; simp] at this

/-- one zero of the first run of `X` turned into a one -/
theorem adj_first (hn : 0<n) (k : Kind) (ev : X.length % 2 = 0) (h : X.sum = n) (e : shape k X Y) :
    OrbAdj hn (zw n X) (zw n Y) := by
  have len := spell_length X
  rw [h] at len
  cases k with
  | S =>
    match X, Y, e with
    | z::V, j::o::k::V', e =>
      obtain ⟨rfl,rfl,rfl⟩ := e
      have a : spell ((j+1+k)::V) = List.replicate j false ++ false :: (List.replicate k false ++ spell (0::V)) := by
        rw [spell_zero,show j+1+k=j+(k+1) by omega,←List.replicate_append_replicate,List.replicate_succ]; simp
      have b : spell (j::1::k::V) = List.replicate j false ++ true :: (List.replicate k false ++ spell (0::V)) := by
        rw [spell,spell_zero k]; simp
      rw [zw,zw,a,b]; exact edge_split hn _ _ (by rw [←a,len])
  | L =>
    match X, Y, e with
    | z::V, k::V', e =>
      obtain ⟨rfl,rfl⟩ := e
      have od : V.length % 2 = 1 := by simp at ev; omega
      have a : spell ((k+1)::V) = [] ++ false :: (List.replicate k false ++ spell (0::V)) := by
        rw [spell_zero,List.replicate_succ]; simp
      have b : spell (k::bump V 1) = (List.replicate k false ++ spell (0::V)) ++ [true] := by
        rw [spell_zero,spell_bump1 V 1 od]; simp
      have q := edge_split hn [] (List.replicate k false ++ spell (0::V)) (by rw [←a,len])
      have r := RunWords.rot_swap hn [true] (List.replicate k false ++ spell (0::V)) (by
        rw [a] at len; simpa using len)
      rw [zw,zw,a,b,r]
      apply adj_rot 0 (n-1%n)
      rw [rot_nil,show ([true]:List Bool).length = 1 from rfl,RunWords.unrot]; exact q
  | R =>
    match X, Y, e with
    | z::o::V, j::o'::V', e =>
      obtain ⟨rfl,rfl,rfl⟩ := e
      have a : spell ((j+1)::o::V) = List.replicate j false ++ false :: (List.replicate o true ++ spell V) := by
        rw [spell,List.replicate_succ']; simp
      have b : spell (j::(o+1)::V) = List.replicate j false ++ true :: (List.replicate o true ++ spell V) := by
        rw [spell,List.replicate_succ]; simp
      rw [zw,zw,a,b]; exact edge_split hn _ _ (by rw [←a,len])
  | M =>
    match X, e with
    | z::o::V, e =>
      obtain ⟨rfl,ne,rfl⟩ := e
      have a : spell (1::o::V) = [] ++ false :: (List.replicate o true ++ spell V) := by
        rw [spell]; simp
      have b : spell (bump V (o+1)) = spell V ++ List.replicate (o+1) true :=
        spell_bump V _ (by simp at ev; omega) ne
      have q := edge_split hn [] (List.replicate o true ++ spell V) (by rw [←a,len])
      have r := RunWords.rot_swap hn (List.replicate (o+1) true) (spell V) (by
        rw [a] at len; simpa [Nat.add_right_comm] using len)
      rw [zw,zw,a,b,r]
      apply adj_rot 0 (n-(List.replicate (o+1) true).length%n)
      rw [rot_nil,RunWords.unrot,List.replicate_succ]; exact q

theorem adj_of (hn : 0<n) (k : Kind) (r s : Nat) (ex : X.length % 2 = 0) (ey : Y.length % 2 = 0)
    (hx : X.sum = n) (hy : Y.sum = n) (e : shape k (rt r X) (rt s Y)) : OrbAdj hn (zw n X) (zw n Y) := by
  obtain ⟨i,hi⟩ := zw_rt hn hx ex r
  obtain ⟨j,hj⟩ := zw_rt hn hy ey s
  apply adj_rot i j
  rw [←hi,←hj]
  apply adj_first hn k _ _ e
  · simp [rt]; omega
  · rw [rt,List.sum_append_nat,Nat.add_comm,←List.sum_append_nat,List.take_append_drop]; exact hx

/-! ### Consecutive canonical words -/
open Opus03.Order (rankFrom) in
theorem rankFrom_append (u v : List Bool) : ∀ p, ∃ q, rankFrom p (u++v) = rankFrom p u * 2^v.length + rankFrom q v ∧
    ∀ v', v'.length = v.length → rankFrom p (u++v') = rankFrom p u * 2^v.length + rankFrom q v' := by
  induction u with
  | nil => intro p; exact ⟨p,by simp [rankFrom],fun v' _ => by simp [rankFrom]⟩
  | cons a u ih =>
    intro p
    obtain ⟨q,h1,h2⟩ := ih (p^^a)
    refine ⟨q,?_,fun v' l => ?_⟩
    · simp only [List.cons_append,rankFrom,h1,List.length_append,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
    · simp only [List.cons_append,rankFrom,h2 v' l,List.length_append,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,l]

open Opus03.Order (rankFrom) in
theorem rank_zeros (c : Nat) : rankFrom false (List.replicate c false) = 0 ∧
    rankFrom true (List.replicate c false) + 1 = 2^c := by
  induction c with
  | zero => simp [rankFrom]
  | succ c ih => simp [List.replicate_succ,rankFrom,ih.1]; have := ih.2; omega

/-- the two Gray steps: the last letter, or the letter before the last 1 -/
def GrayStep (a b : List Bool) : Prop :=
  (∃ u, a = u++[false] ∧ b = u++[true]) ∨
  (∃ u c, a = u++false::true::List.replicate c false ∧ b = u++true::true::List.replicate c false)

theorem gray_rank {a b : List Bool} (g : GrayStep a b) :
    Opus03.Order.rank a + 1 = Opus03.Order.rank b ∨ Opus03.Order.rank b + 1 = Opus03.Order.rank a := by
  unfold Opus03.Order.rank
  rcases g with ⟨u,rfl,rfl⟩|⟨u,c,rfl,rfl⟩
  · obtain ⟨q,h1,h2⟩ := rankFrom_append u [false] false
    rw [h1,h2 [true] rfl]
    cases q <;> simp [Opus03.Order.rankFrom] <;> omega
  · obtain ⟨q,h1,h2⟩ := rankFrom_append u (false::true::List.replicate c false) false
    rw [h1,h2 (true::true::List.replicate c false) (by simp)]
    obtain ⟨z1,z2⟩ := rank_zeros c
    cases q <;> simp [Opus03.Order.rankFrom,z1,Nat.pow_succ] <;> omega

theorem next_of_rank {a b : List Bool} (hn : 0<n) (la : a.length = n) (lb : b.length = n)
    (ba : Big (strm hn a)) (bb : Big (strm hn b))
    (h : Opus03.Order.rank a + 1 = Opus03.Order.rank b) : OriginalNext n (strm hn b) (strm hn a) := by
  refine ⟨hn,strmPer hn b,strmPer hn a,bb,ba,?_,?_⟩
  · rw [Opus03.strm_ltG hn la lb,Opus03.Order.ltG_iff (by omega)]; omega
  · intro z pz _ h1 h2
    have e : z = strm hn (Opus03.pre z n) := by
      have l := Opus03.pre_length n z
      apply EqP.all (n:=n) _ pz (strmPer hn _) hn
      intro i hi
      have := Opus03.pre_get n z i (by omega)
      simp only [strm,stream,RunWords.toWord,Nat.mod_eq_of_lt hi,List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega),this]; rfl
    have l := Opus03.pre_length n z
    rw [e] at h1 h2
    rw [Opus03.strm_ltG hn la l,Opus03.Order.ltG_iff (by omega)] at h1
    rw [Opus03.strm_ltG hn l lb,Opus03.Order.ltG_iff (by omega)] at h2
    omega

/-- valid list of a canonical word outside every repair zone -/
def Saf (hn : 0<n) (X : Z) : Prop := Valid n X ∧ Safe n (strm hn (tagL X))

theorem near_next {Q P : List (Word n)} (pr : Dispatch.Protected hn (DD.Blocks.keep []) Q P) {x y : W}
    (sx : Safe n x) (sy : Safe n y) (h : OriginalNext n x y) : DD.Link (tag n x) (tag n y) P :=
  DD.Blocks.survives pr.order h sy.2.2.1 pr.stable
    (DD.Blocks.retained.mpr ⟨x,.inr sx,rfl⟩) (DD.Blocks.retained.mpr ⟨y,.inr sy,rfl⟩)

theorem near_gray {Q P : List (Word n)} (pr : Dispatch.Protected hn (DD.Blocks.keep []) Q P)
    (hX : Saf hn X) (hY : Saf hn Y) (g : GrayStep (tagL X) (tagL Y)) : Near P (zw n X) (zw n Y) := by
  rw [zw_tag hn hX.1,zw_tag hn hY.1]
  rcases gray_rank g with h|h
  · exact .inr (near_next pr hY.2 hX.2 (next_of_rank hn hX.1.tag_length hY.1.tag_length hX.2.1 hY.2.1 h))
  · exact .inl (near_next pr hX.2 hY.2 (next_of_rank hn hY.1.tag_length hX.1.tag_length hY.2.1 hX.2.1 h))
end Board4

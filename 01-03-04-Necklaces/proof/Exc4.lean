import Tops4
import ExceptionalTrace
/-! The exceptional trace as it is used by the board: `ExcTrace` (degree balance) and the one-piece
statement `Chain5` (connectivity), both read off the same path. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
/-- the four consecutive edges of `P` at the repaired zone -/
structure Chain5 (n x : Nat) (P : List (Word n)) : Prop extends ExcTrace n x P where
  l1 : DD.Link (zw n (wCAB x)) (zw n (wCAA x)) P
  l2 : DD.Link (zw n (wCAA x)) (zw n (Opus05.wAAA x)) P
  l3 : DD.Link (zw n (Opus05.wAAA x)) (zw n (wABA x)) P
  l4 : DD.Link (zw n (wABA x)) (zw n (wCBA x)) P
  l5 : DD.Link (zw n (wCBA x)) (zw n (wCBB x)) P
  l6 : DD.Link (zw n (Opus05.wBBB x)) (zw n (Opus05.wTop x)) P
end Board4
namespace Opus05
open DD DD.Blocks DD.Blocks.Repair Opus01 Board4
variable {x : Nat}

theorem Joint.chain {D : Data x} {Q P pre s1 post : List (Word ((x+1)*(2+1)))} (h : 6≤x) (_ev : x%2=0)
    (J : Joint x D Q P pre s1 post) : Chain5 ((x+1)*(2+1)) x P := by
  have ρ := J.ring
  obtain ⟨pl,pe⟩ := J.preEnd
  obtain ⟨sl,se⟩ := J.s1Start
  obtain ⟨tl,te⟩ := J.s1End
  obtain ⟨ql,qe⟩ := J.postStart
  have tg := fun (X : List Nat) (v : Opus03.Valid ((x+1)*(2+1)) X) => (tag_cz (pos3 x) v)
  have mk : ∀ {X : List Nat}, Opus03.Valid ((x+1)*(2+1)) X → Clr D (st x X) → mark _ (Clr D) (en x X)=true := by
    intro X v c; exact marked.mpr ⟨_,c,tg X v⟩
  have mAAA := mk (vAAA h) (cAAA ρ)
  have mABA := mk (vABA h) (cABA ρ)
  have mCAA := mk (vCAA h) (cCAA ρ)
  have mCAB := mk (vCAB h) (cCAB ρ)
  have mCBA := mk (vCBA h) (cCBA ρ)
  have mCBB := mk (vCBB h) (cCBB ρ)
  have mBBB := mk (vBBB h) (cBBB ρ)
  have mTop : mark _ (Clr D) (en x (wTop x))=true := mk (vTop h) (topClear ρ)
  have nd : Q.Nodup := orderedNodup J.prot.order
  have sp := J.split
  -- links of Q
  have q1 : DD.Link (en x (wCAB x)) (en x (wCAA x)) Q := by
    have := survives J.prot.order (next_CAB_CAA ρ) ⟨0,cz_head _⟩ (keep:=fun _ => true) ⟨rfl,fun _ _ _ _ g => g⟩ rfl rfl
    rwa [tg _ (vCAB h),tg _ (vCAA h)] at this
  have q2 : DD.Link (en x (wCBA x)) (en x (wCBB x)) Q := by
    have := survives J.prot.order (next_CBA_CBB ρ) ⟨0,cz_head _⟩ (keep:=fun _ => true) ⟨rfl,fun _ _ _ _ g => g⟩ rfl rfl
    rwa [tg _ (vCBA h),tg _ (vCBB h)] at this
  have q3 : DD.Link (en x (wBBB x)) (en x (wTop x)) Q := by
    have := survives J.prot.order (nextTop ρ) ⟨0,cz_head _⟩ (keep:=fun _ => true) ⟨rfl,fun _ _ _ _ g => g⟩ rfl rfl
    rwa [tg _ (vBBB h),tg _ (vTop h)] at this
  have q1' : DD.Link (en x (wCAB x)) (en x (wCAA x)) pre := by
    refine linkLeft (m:=s1++([en x (wABA x),en x (wAAA x)]++post)) ?_ ?_ (by rw [pe];simp)
    · rw [sp] at nd;simpa using nd
    · rw [sp] at q1;simpa using q1
  have q2' : DD.Link (en x (wCBA x)) (en x (wCBB x)) s1 := by
    have a : DD.Link (en x (wCBA x)) (en x (wCBB x)) (s1++([en x (wABA x),en x (wAAA x)]++post)) := by
      refine linkRight (l:=pre) ?_ ?_ (by rw [se];simp)
      · rw [sp] at nd;simpa using nd
      · rw [sp] at q2;simpa using q2
    refine linkHead (c:=en x (wABB x)) ?_ a (by rw [se];simp) ⟨tl,te⟩ ?_
    · have b := nd;rw [sp] at b
      have : (pre++(s1++([en x (wABA x),en x (wAAA x)]++post))).Nodup := by simpa using b
      exact (List.nodup_append.mp this).2.1
    · intro e
      have := zw_inj (pos3 x) (vCBA h) (vABB h) e
      simp [wCBA,wABB] at this
  have q3' : DD.Link (en x (wBBB x)) (en x (wTop x)) post := by
    refine linkRight (l:=pre++s1++[en x (wABA x),en x (wAAA x)]) ?_ ?_ (by rw [qe];simp)
    · rw [sp] at nd;simpa using nd
    · rw [sp] at q3;simpa using q3
  -- links of P
  have go : ∀ {a b}, DD.Link a b (pre++[en x (wAAA x),en x (wABA x)]++s1++post) →
      mark _ (Clr D) a=true → mark _ (Clr D) b=true → Link a b P := fun l a b => J.clear.2 _ _ a b l
  have l1 := go (by obtain ⟨u,v,e⟩ := q1';exact ⟨u,v++[en x (wAAA x),en x (wABA x)]++s1++post,by rw [e];simp⟩) mCAB mCAA
  have l2 := go (a:=en x (wCAA x)) (b:=en x (wAAA x)) ⟨pl,en x (wABA x)::(s1++post),by rw [pe];simp⟩ mCAA mAAA
  have l3 := go (a:=en x (wAAA x)) (b:=en x (wABA x)) ⟨pre,s1++post,by simp⟩ mAAA mABA
  have l4 := go (a:=en x (wABA x)) (b:=en x (wCBA x)) ⟨pre++[en x (wAAA x)],sl++post,by rw [se];simp⟩ mABA mCBA
  have l5 := go (by obtain ⟨u,v,e⟩ := q2';exact ⟨pre++[en x (wAAA x),en x (wABA x)]++u,v++post,by rw [e];simp⟩) mCBA mCBB
  have l6 := go (by obtain ⟨u,v,e⟩ := q3';exact ⟨pre++[en x (wAAA x),en x (wABA x)]++s1++u,v,by rw [e];simp⟩) mBBB mTop
  exact ⟨⟨.inl l4,.inr l1,.inl l5,.inl l6⟩,l1,l2,l3,l4,l5,l6⟩
end Opus05
namespace Board4
/-- **One path for both uses**, for every odd `n ≥ 17`. -/
theorem path_exists {n : Nat} (hn : 0<n) (n17 : 17≤n) (odd : n%2=1) :
    ∃ Q P, Prot hn Q P ∧ ∀ x, n=3*(x+1) → Chain5 n x P := by
  by_cases t : n%3=0
  · obtain ⟨x,rfl⟩ : ∃ x, n=(x+1)*(2+1) := ⟨n/3-1,by omega⟩
    obtain ⟨D,Q,P,pre,s1,post,J⟩ := Opus05.jointTrace (x:=x) (by omega) (by omega)
    refine ⟨Q,P,J.prot,fun y e => ?_⟩
    have : x=y := by omega
    subst this
    exact J.chain (by omega) (by omega)
  · obtain ⟨Q,P,pr⟩ := Dispatch.protectedBase hn odd
    exact ⟨Q,P,pr,fun x e => absurd e (by omega)⟩
end Board4

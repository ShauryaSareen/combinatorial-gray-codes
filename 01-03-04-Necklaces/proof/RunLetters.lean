import RunBridge
import BoardData
import ZoneFacts
import Tracked
/-! Letters of the canonical word written as a zero-first run list `X = [z₁,o₁,…,z_k,o_k]`, i.e.
`1 0^z₁ 1^o₁ … 0^z_k 1^(o_k-1)`, and its two other names: Agent 03's `strm hn (tagL X)` (whose order is
decided by `better`) and Agent 04's list entry `zw n X`. -/
namespace Opus05
open DD DD.Blocks Opus03 Board4

theorem spell_run : ∀ X : List Nat, spell X=Order.runWord false X
  | [] => rfl
  | [z] => by simp [spell,Order.runWord]
  | z::o::s => by simp [spell,Order.runWord,spell_run s]

/-- the canonical stream of a zero-first list -/
def cz (n : Nat) (X : List Nat) : W := loop n (fun i => (true::spell X).getD i false)

theorem spell_length : ∀ X : List Nat, (spell X).length=X.sum
  | [] => rfl
  | [z] => by simp [spell]
  | z::o::s => by simp [spell,spell_length s]

theorem cz_strm {n : Nat} (hn : 0<n) {X : List Nat} (v : Valid n X) : cz n X=strm hn (tagL X) := by
  funext i
  have l : (Order.runWord false X).length=n := by rw [←spell_run,spell_length,v.sum]
  have m := Nat.mod_lt i hn
  simp only [cz,DD.loop,strm,stream,RunWords.toWord,tagL,spell_run]
  generalize i%n=j at m
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.getD_cons_succ,List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_dropLast,if_pos (by omega)]

theorem cz_per (n : Nat) (X : List Nat) : Per (cz n X) n := loopPer _ _
theorem cz_head {n : Nat} (X : List Nat) : cz n X 0=true := by simp [cz,DD.loop]

theorem cz_letter {n : Nat} {X : List Nat} {i : Nat} (l : i+1<n) : cz n X (i+1)=(spell X).getD i false := by
  simp [cz,DD.loop,Nat.mod_eq_of_lt l]

theorem cz_get {n : Nat} {X : List Nat} {i : Nat} (l : i<n) :
    cz n X i=if i=0 then true else (spell X).getD (i-1) false := by
  cases i with
  | zero => simp [cz_head]
  | succ i => simp [cz_letter l]

theorem last_letter {n : Nat} {X : List Nat} (v : Valid n X) : (spell X).getD (n-1) false=true := by
  obtain ⟨U,e,_,l⟩ := v.tag
  rw [spell_run,e,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),show n-1-U.length=0 by omega];rfl

/-- the list entry of the canonical word is Agent 04's `zw` -/
theorem tag_cz {n : Nat} (hn : 0<n) {X : List Nat} (v : Valid n X) : tag n (cz n X)=zw n X := by
  funext i
  rw [Opus01.tag_letter]
  have g := i.isLt
  have r : zw n X i=(spell X).getD i.val false := rfl
  rw [r]
  by_cases l : i.val+1<n
  · rw [Nat.add_comm];exact cz_letter l
  rw [show 1+i.val=n+0 by omega,(cz_per n X).atAdd,cz_head,show i.val=n-1 by omega,last_letter v]

theorem spell_getD (z o : Nat) (s : List Nat) (i : Nat) :
    (spell (z::o::s)).getD i false=
      if i<z then false else if i<z+o then true else (spell s).getD (i-(z+o)) false := by
  simp only [spell,List.append_assoc,List.getD_eq_getElem?_getD]
  by_cases a : i<z
  · rw [if_pos a,List.getElem?_append_left (by simpa using a)];simp [a]
  rw [if_neg a,List.getElem?_append_right (by simpa using a)]
  simp only [List.length_replicate]
  by_cases b : i<z+o
  · rw [if_pos b,List.getElem?_append_left (by simp;omega)];simp [show i-z<o by omega]
  rw [if_neg b,List.getElem?_append_right (by simp;omega)]
  simp [Nat.sub_sub]
theorem spell_nil (i : Nat) : (spell []).getD i false=false := by simp [spell]

/-- position i of `0^z₁ 1^o₁ …` holds a one -/
def ones : List Nat → Nat → Prop
  | z::o::s, i => ¬i<z ∧ (i<z+o ∨ ones s (i-(z+o)))
  | _, _ => False
theorem spell_ones : ∀ (X : List Nat) (i : Nat), (spell X).getD i false=true ↔ ones X i
  | [], i => by simp [spell,ones]
  | [z], i => by simp [spell,ones,List.getD_eq_getElem?_getD,List.getElem?_replicate];split <;> rfl
  | z::o::s, i => by
    rw [spell_getD,ones,←spell_ones s]
    by_cases a : i<z
    · simp [a]
    by_cases b : i<z+o <;> simp [a,b]
theorem cz_ones {n : Nat} {X : List Nat} {i : Nat} (l : i<n) : cz n X i=true ↔ (i=0 ∨ ones X (i-1)) := by
  rw [cz_get l,←spell_ones]
  by_cases a : i=0 <;> simp [a]

/-- strict Gray order of two such words, as arithmetic -/
theorem cz_lt {n : Nat} (hn : 0<n) {X Y : List Nat} (v : Valid n X) (w : Valid n Y) :
    better true 0 X Y ↔ cz n Y ≺ cz n X := by
  rw [cz_strm hn v,cz_strm hn w];exact better_strict hn v w
theorem cz_le {n : Nat} (hn : 0<n) {X Y : List Nat} (v : Valid n X) (w : Valid n Y) :
    better false 0 X Y ↔ cz n Y ≼ cz n X := by
  rw [cz_strm hn v,cz_strm hn w];exact better_iff hn v w
theorem cz_inj {n : Nat} (hn : 0<n) {X Y : List Nat} (v : Valid n X) (w : Valid n Y) :
    cz n X=cz n Y ↔ X=Y := by
  rw [cz_strm hn v,cz_strm hn w];exact tag_inj hn v w
theorem zw_inj {n : Nat} (hn : 0<n) {X Y : List Nat} (v : Valid n X) (w : Valid n Y)
    (e : zw n X=zw n Y) : X=Y := by
  rw [←tag_cz hn v,←tag_cz hn w] at e
  exact (cz_inj hn v w).mp (Repair.tagInj hn (cz_per _ _) (cz_per _ _) e)
end Opus05

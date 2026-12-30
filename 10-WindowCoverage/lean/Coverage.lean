import Walk
import Repair
namespace Edits
open Phase Alignment

-- Every core that stops from both ends occurs on a selected board.
theorem place (a b k : Nat) (v : W) (len : a + v.length + b + 2 = k)
    (left : ¬live start (v++[true])) (right : ¬live start (v.reverse++[true])) :
    ∃ x, selected k x ∧ Reads x (Z a ++ true::(v++[true]++Z b)) := by
  have z : false ∈ v := by simpa using hasZero _ left
  let l := read .left start (v++[true])
  let r := read .right start (v.reverse++[true])
  rcases exists_fill a b l r with ⟨u,hu,e⟩|⟨u,hu,e⟩
  · let t := v++[true]++Z b++u
    refine ⟨[true]++t++[true],⟨t,by simp [t,Z,hu];omega,rfl,by simp [t,z],?_⟩,
      .inr ⟨a,u++[true],by simp [t]⟩⟩
    have el : read .left start (t++[true]) = l := by
      simpa [t,l] using stable .left start (v++[true]) (Z b++u++[true]) left
    have er : read .right start (t.reverse++[true].reverse) = score R u b r := by
      have h : t.reverse++[true].reverse =
          u.reverse ++ (Z b ++ true::(v.reverse++[true])) := by simp [t,Z]
      rw [h]
      exact run_score R u b (v.reverse++[true])
    rw [el,er]
    exact e
  · let t := u.reverse++Z a++[true]++v
    let p := [true]++u.reverse
    refine ⟨[true]++t++[true],⟨t,by simp [t,Z,hu];omega,rfl,by simp [t,z],?_⟩,
      .inl ⟨p.length,b,[],?_⟩⟩
    · have el : read .left start (t++[true]) = score L u a l := by
        have h : t++[true] = u.reverse ++ (Z a ++ true::(v++[true])) := by simp [t]
        rw [h]
        exact run_score L u a (v++[true])
      have er : read .right start (t.reverse++[true].reverse) = r := by
        simpa [t,r,Z] using stable .right start (v.reverse++[true]) (Z a++u++[true]) right
      rw [el,er]
      exact e
    · rw [show [true]++t++[true] = p++(Z a ++ true::(v++[true])) by simp [p,t],List.drop_append]
      rw [List.drop_length, Nat.sub_self, List.drop_zero]
      simp

theorem coverage (k : Nat) (V : PredW) (zero : V (Z (k+1)))
    (a1 : ∀ x, selected k x → V x)
    (a2 : ∀ x, repair k id x → V x)
    (a3 : ∀ x, repair k List.reverse x → V x)
    (w : W) (hw : w.length=k) : Seen V w := by
  have plain (h : bad w) : Seen V w :=
    ⟨w++[false],a2 _ ⟨w,hw,h,rfl⟩,.inl ⟨0,0,[false],by simp [Z]⟩⟩
  have back (h : bad w.reverse) : Seen V w :=
    ⟨w++[false],a3 _ ⟨w.reverse,by simp [hw],h,by simp⟩,.inl ⟨0,0,[false],by simp [Z]⟩⟩
  rcases first w with e|⟨a,t,rfl⟩
  · exact ⟨_,zero,by rw [e]; exact zeroRead _ _⟩
  rcases last t with e|⟨b,v,rfl⟩
  · exact plain (badZero a t ⟨[],t.length,e,by simp [live]⟩)
  by_cases l : live start (v++[true])
  · exact plain (badZero a _ ⟨_,b,rfl,l⟩)
  by_cases r : live start (v.reverse++[true])
  · apply back
    simpa [Z] using badZero b (v.reverse++[true]++Z a) ⟨_,a,rfl,r⟩
  obtain ⟨x,sel,h⟩ := place a b k v (by simp [Z] at hw;omega) l r
  exact ⟨x,a1 _ sel,h⟩

-- The actual cost estimate of this walk; slightly smaller than D of Theorem 8.
def overhead (k : Nat) := lc (k+1) start (k-1) + 4*(k+1)*C3 (k+2)
def D (k : Nat) := 4*C4 (k+1)+2*(k+1)*(C2 k+2*(k+1)+C3 k+2*C3 (k+2))

theorem overhead_le (k : Nat) (hk : 2 ≤ k) : overhead k ≤ D k := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  unfold overhead D
  simp only [Nat.add_sub_cancel,lc,C4,C3,C2]
  grind

theorem walkUpper (k B : Nat) (hk : 2 ≤ k) (hb : k ≤ B) :
    ∃ m, Covers k B m ∧ 5*m ≤ 2^k + 5*overhead k := by
  obtain ⟨c,u,h⟩ := selectedWalk k B hk hb
  have v := repairWalk k B hb id (fun _ => rfl)
  have w := repairWalk k B hb List.reverse (fun _ => List.length_reverse)
  have t := u.join (r:=fun x => selected k x ∨ repair k id x) v (fun _ e => e)
  obtain ⟨m,V,T,e,p⟩ := t.join (r:=fun x =>
    (selected k x ∨ repair k id x) ∨ repair k List.reverse x) w (fun _ e => e)
  refine ⟨m,⟨_,V,T,coverage k V T.ends.1 (fun x b => p x (.inl (.inl b)))
    (fun x b => p x (.inl (.inr b))) (fun x b => p x (.inr b))⟩,?_⟩
  unfold overhead
  simp only [Nat.mul_assoc] at e ⊢
  omega
end Edits

import Parity
import Mixed

namespace Tracks
variable {n P : Nat}

theorem repeat_per (C : Code n P) (t k : Nat) : C.f (t+k*P)=C.f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,C.per,ih]

theorem same_phase (C : Code n P) {a b : Nat} (h : a%P=b%P) :
    C.f a = C.f b := by
  obtain ⟨k,l,e⟩ := Nat.mod_eq_mod_iff.mp h
  have q := congrArg C.f e
  rwa [repeat_per,repeat_per] at q

theorem rigid_point (C : Code n P) (hn : n%2=1) (hp : 4 ∣ P)
    {a b : Nat} {z : Bool} (h : ∀ t, C.f (t+a) = (C.f (t+b) ^^ z)) :
    a%P=b%P ∧ z=false := by
  let r := P-b%P
  have hr : (r+b)%P=0 := by
    rw [← Nat.add_mod_mod]
    have g := Nat.mod_lt b C.pos
    have e : r+b%P=P := by unfold r;omega
    rw [e,Nat.mod_self]
  have hz (t : Nat) : C.f (t+(r+a)) = (C.f t ^^ z) := by
    rw [← Nat.add_assoc,h, Nat.add_assoc]
    have e : (t+(r+b))%P = t%P := by rw [← Nat.add_mod_mod,hr,Nat.add_zero]
    rw [same_phase C e]
  have hc : ∀ t, change C.f (t+(r+a)) = change C.f t :=
    (offset_iff C.f (r+a) 0).mpr ⟨z,hz⟩
  have hd := Nat.mod_eq_zero_of_dvd (oddTrivial C hn hp hc)
  have hab : a%P=b%P := by
    obtain ⟨k,l,e⟩ := Nat.mod_eq_mod_iff.mp (hd.trans hr.symm)
    exact Nat.mod_eq_mod_iff.mpr ⟨k,l,by omega⟩
  have hb := h 0
  simp only [Nat.zero_add,same_phase C hab] at hb
  refine ⟨hab,?_⟩
  cases z with
  | false => rfl
  | true => cases e : C.f b <;> simp [e] at hb

theorem oddSigned_iff (C : Code n P) (hn : n%2=1) (hp : 4 ∣ P)
    (d : Nat) (π : Nat → Nat) (z : Signal) :
    Signed C d π z ↔ ∀ i, i<n → (d+C.a i)%P=C.a (π i)%P ∧ z i=false := by
  constructor
  · intro h i hi
    apply rigid_point C hn hp
    intro t
    rw [← Nat.add_assoc]
    exact h i hi t
  · intro h i hi t
    obtain ⟨a,b⟩ := h i hi
    rw [b,Bool.xor_false,Nat.add_assoc]
    apply same_phase C
    rw [← Nat.add_mod_mod t (d+C.a i),a,Nat.add_mod_mod]

theorem fifteen (C : Code 15 P) (h : 32730<P) : P=32760 := by
  have a : P ≤ 32766 := oddUpper C (by decide) (by decide)
  have b : 30 ∣ P := periodDiv C
  omega

theorem fifteen_exclusion (C : Code 15 P) (A : Block C 5) : P ≤ 32730 := by
  have h := blockBound A.shift A.proper A.closed A.surj A.stable A.sign
  have b : 30 ∣ P := periodDiv C
  change P + 32 ≤ 32768 at h
  omega

theorem equality_omits {C : Code n P} {m : Nat} (A : Block C m)
    (eq : P+2^m=2^n) (w : List Bool) (hw : w.length=n) :
    (∀ t, t<P → tab n (row C t)≠w) ↔ w ∈ A.family := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hh
    have f := capacity C (w::A.family) (List.nodup_cons.mpr ⟨hh,A.simple⟩) (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hw
      · exact A.width hu) (by
      intro u hu t ht
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h t ht
      · exact A.misses hu t)
    rw [List.length_cons,A.size] at f
    omega
  · intro h t _
    exact A.misses h t

end Tracks

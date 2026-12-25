import Bounds

namespace Tracks
variable {n P : Nat}

structure Block (C : Code n P) (m : Nat) where
  d : Nat
  π : Nat → Nat
  ρ : Nat → Nat
  z : Signal
  s : Signal
  shift : Signed C d π z
  proper : ¬ P ∣ d
  closed : ∀ i, i<n → π i<n
  surj : Onto n m ρ
  stable : ∀ i, i<n → ρ (π i)=ρ i
  sign : ∀ i, i<n → (s (π i) ^^ z i) = s i

variable {C : Code n P} {p q : Nat}

def Block.family (A : Block C p) := (cube p).map (copy n A.ρ A.s)

theorem Block.size (A : Block C p) : A.family.length = 2^p := by
  simp [Block.family,cube_size]

theorem Block.simple (A : Block C p) : A.family.Nodup :=
  map_nodup (cube_nodup p) (fun _ ha _ hb => copy_inj A.surj A.s ha hb)

theorem Block.width (A : Block C p) {w : List Bool} (hw : w ∈ A.family) : w.length=n := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  simp [copy,tab]

theorem Block.misses (A : Block C p) {w : List Bool} (hw : w ∈ A.family)
    (t : Nat) : tab n (row C t) ≠ w := by
  intro he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  apply avoided A.shift A.proper t
  intro i hi
  rw [← bits_tab hi (row C t),← bits_tab (A.closed i hi) (row C t),he]
  simp only [copy,bits_tab hi,bits_tab (A.closed i hi),
    A.stable i hi,Bool.xor_assoc,A.sign i hi]

theorem Block.related (A : Block C p) {w v : List Bool}
    (hw : w ∈ A.family) (hv : v ∈ A.family) {i j : Nat} (hi : i<n) (hj : j<n)
    (he : A.ρ i = A.ρ j) (h : bits w i = bits v i) :
    bits w j = bits v j := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
  simp only [copy,bits_tab hi,he] at h
  have eq : bits a (A.ρ j) = bits b (A.ρ j) := by
    cases e : A.s i <;> simp [e] at h <;> exact h
  simp only [copy,bits_tab hj,eq]

def Interlaces (A : Block C p) (B : Block C q) :=
  ∀ i j, i<n → j<n → ∃ k, k<n ∧ A.ρ i = A.ρ k ∧ B.ρ k = B.ρ j

theorem overlap (A : Block C p) (B : Block C q) (g : Interlaces A B) (hn : 0<n) :
    (A.family.filter (fun w => decide (w ∈ B.family))).length ≤ 2 := by
  let L := A.family.filter (fun w => decide (w ∈ B.family))
  let f := fun w => bits w 0
  have h : (L.map f).Nodup := by
    apply map_nodup (List.filter_sublist.nodup A.simple)
    intro a ha b hb he
    simp only [List.mem_filter,decide_eq_true_eq] at ha hb
    apply word_eq ((A.width ha.1).trans (A.width hb.1).symm)
    intro j hj
    rw [A.width ha.1] at hj
    obtain ⟨k,hk,e1,e2⟩ := g 0 j hn hj
    exact B.related ha.2 hb.2 hk hj e2 (A.related ha.1 hb.1 hn hk e1 he)
  have all : ∀ a, a ∈ L.map f → a ∈ [false,true] := by
    intro a _
    cases a <;> simp
  simpa [L] using count_subset h all

theorem filter_split {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter (fun w => !(f w))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [h] <;> omega

theorem mixedBound (A : Block C p) (B : Block C q) (g : Interlaces A B) (hn : 0<n) :
    P + 2^p + 2^q ≤ 2^n + 2 := by
  let f := fun w => decide (w ∈ B.family)
  let L := A.family.filter (fun w => !(f w))
  have h : (L ++ B.family).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup A.simple,B.simple,?_⟩
    intro a ha b hb he
    subst b
    simp [L,f,hb] at ha
  have e : ∀ w, w ∈ L ++ B.family → w ∈ A.family ∨ w ∈ B.family := by
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact Or.inl (List.mem_filter.mp hw).1
    · exact Or.inr hw
  have t := capacity C _ h
    (fun w hw => (e w hw).elim (A.width) (B.width))
    (fun w hw i _ => (e w hw).elim (fun x => A.misses x i) (fun x => B.misses x i))
  rw [List.length_append,B.size] at t
  have a : (A.family.filter f).length + L.length = 2^p :=
    (filter_split _ _).trans A.size
  have b : (A.family.filter f).length ≤ 2 := overlap A B g hn
  omega

end Tracks

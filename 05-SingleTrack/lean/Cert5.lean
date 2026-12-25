import Std
/-! F1-08. Finite data for dimension five: a Hamilton path 0 → 1 of the 5-cube with two edges
    inside each of its ten faces, all twenty distinct. Kernel evaluation only. -/
namespace Select
/-! ## Dimension five -/
def tour5 : List Nat := [0,16,24,8,10,2,18,26,27,11,3,19,17,25,9,13,12,4,20,28,29,21,23,31,30,22,6,14,15,7,5,1]
/-- positions in tour5 of two edges for each of the ten faces -/
def slots5 : List Nat := [2,0,11,10,13,12,22,23,4,3,16,15,17,5,7,8,14,9,6,1]
def place5 (r : Nat) (c : Bool) (k : Nat) : Nat := slots5.getD (4*r+(if c then 2 else 0)+k) 0
def vert (k : Nat) : Nat := tour5.getD k 0

theorem code_of (b0 b1 b2 b3 b4 : Bool) : ∃ k<32, k.testBit 0=b0 ∧ k.testBit 1=b1 ∧ k.testBit 2=b2 ∧
    k.testBit 3=b3 ∧ k.testBit 4=b4 := by
  revert b0 b1 b2 b3 b4; decide

theorem steps5 : ∀ e∈tour5.zip tour5.tail, ∃ a<5, e.1.testBit a≠e.2.testBit a ∧
    ∀ b<5, b≠a → e.1.testBit b=e.2.testBit b := by decide +kernel
theorem all5 : ∀ k<32, k∈tour5 := by decide +kernel
theorem lt5 : ∀ k∈tour5, k<32 := by decide +kernel
theorem code_inj5 : ∀ k<32, ∀ l<32, (∀ a<5, k.testBit a=l.testBit a) → k=l := by decide +kernel
theorem place_ok : ∀ r<5, ∀ c, ∀ k<2, place5 r c k<31 ∧ (vert (place5 r c k)).testBit r=c ∧
    (vert (place5 r c k+1)).testBit r=c := by decide +kernel
def slotIx : List (Nat×Bool×Nat) :=
  (List.range 5).flatMap fun r => [false,true].flatMap fun c => (List.range 2).map fun k => (r,c,k)
theorem mem_ix {r k} (hr : r<5) (c) (hk : k<2) : (r,c,k)∈slotIx := by
  refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_flatMap.mpr ⟨c,by cases c <;> simp,
    List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩⟩
theorem place_inj : ∀ r<5, ∀ c, ∀ k<2, ∀ s<5, ∀ d, ∀ l<2, place5 r c k=place5 s d l →
    r=s ∧ c=d ∧ k=l := by
  have h : ∀ a∈slotIx, ∀ b∈slotIx, (place5 a.1 a.2.1 a.2.2!=place5 b.1 b.2.1 b.2.2 || a==b)=true := by
    decide +kernel
  intro r hr c k hk s hs d l hl e
  have := h _ (mem_ix hr c hk) _ (mem_ix hs d hl)
  simpa [e] using this
theorem occurs5 : ∀ i<31, tour5=tour5.take i++vert i::vert (i+1)::tour5.drop (i+2) := by decide +kernel
theorem vert_inj : ∀ i<32, ∀ j<32, vert i=vert j → i=j := by decide +kernel
theorem nodup5 : tour5.Nodup := by decide +kernel
theorem vert_lt : ∀ i<32, vert i<32 := by decide +kernel

end Select

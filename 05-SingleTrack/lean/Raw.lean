import Transfer
import Base

namespace Gray06D
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Membership bit mask with a collision flag, to avoid a quadratic
permutation comparison in the kernel at 504 vertices. -/
def scan : List Nat → Nat × Bool
| [] => (0,true)
| x::xs =>
  let s := scan xs
  (s.1 ||| (1 <<< x),s.2 && !s.1.testBit x)

theorem scan_mem (x) (L : List Nat) : (scan L).1.testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [scan]
  | cons y ys ih =>
    simp only [scan,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    simp [or_comm,eq_comm]

theorem scan_unique (L : List Nat) : (scan L).2 = true ↔ L.Nodup := by
  induction L with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [List.nodup_cons,← scan_mem x xs,← ih]
    simp [scan,and_comm]

def freeList (g : Action) := (List.range (1 <<< g.width)).filter (free g)
def rawCheck (g : Action) (P : List Nat) :=
  (scan P == ((scan (freeList g)).1,true)) && walkB (loop P) && !P.isEmpty

theorem raw_sound {g P} (h : rawCheck g P = true) : RawCycle (FreeWord g) P := by
  simp only [rawCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨eq,walk⟩,ne⟩ := h
  refine ⟨by simpa using ne,(scan_unique _).mp (by rw [eq]),?_,walk_sound walk⟩
  intro x
  rw [← scan_mem,eq]
  change (scan (freeList g)).1.testBit x = true ↔ _
  rw [scan_mem]
  simp [FreeWord,freeList]

def fromOffsetOne (g : Action) (P : List Nat) (W : List (List Nat)) :=
  develop (fun i x => g.rotate x i) (aligned g P (W[1]?.getD [])) g.period

theorem raw5 : RawCycle (FreeWord (ring 5)) (fromOffsetOne (ring 5) q5 q5W) := by
  apply raw_sound
  decide +kernel

theorem raw7 : RawCycle (FreeWord (ring 7)) (fromOffsetOne (ring 7) q7 q7W) := by
  apply raw_sound
  decide +kernel

theorem raw9 : RawCycle (FreeWord (ring 9)) (fromOffsetOne (ring 9) q9 q9W) := by
  apply raw_sound
  decide +kernel

theorem raw3 : RawCycle (FreeWord triples) (fromOffsetOne triples q3 q3W) := by
  apply raw_sound
  decide +kernel
end Gray06D

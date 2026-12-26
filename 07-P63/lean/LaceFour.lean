import LaceDefs
/-! The four-letter case: explicit certificates for all twelve odd endpoints and
both lengths (the three orbit types of the manuscript, already transported). -/
namespace Lace
abbrev W := Fin 4 × Fin 4 × Fin 4 × Fin 4
def start : W := (0,1,2,3)
def exch : W → Fin 3 → W
  | (a,b,c,d), 0 => (b,a,c,d)
  | (a,b,c,d), 1 => (c,b,a,d)
  | (a,b,c,d), 2 => (d,b,c,a)
def trace (v : W) : List (Fin 3) → List W
  | [] => [v]
  | i :: w => v :: trace (exch v i) w
def ends (v : W) (w : List (Fin 3)) : W := w.foldl exch v

def certs : List (W × Nat × List (Fin 3) × List (Fin 3)) := [
  ((0,1,3,2),6,[0,1,0,1,0,2,0,1,0,1,2,1,0,1,0,1,2,1,0,1,0,1,2],[0,1,0,1,0,1]),
  ((0,1,3,2),8,[0,1,0,1,0,2,0,1,0,1,2,1,0,1,0,1,2,1,0,1,0,1,2],[0,1,0,2,0,1,0,2]),
  ((0,2,1,3),6,[2,0,2,0,2,1,2,0,2,0,1,0,2,0,2,0,1,0,2,0,2,0,1],[2,0,2,0,2,0]),
  ((0,2,1,3),8,[2,0,2,0,2,1,2,0,2,0,1,0,2,0,2,0,1,0,2,0,2,0,1],[2,0,2,1,2,0,2,1]),
  ((0,3,2,1),6,[1,0,1,0,1,2,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2],[1,0,1,0,1,0]),
  ((0,3,2,1),8,[1,0,1,0,1,2,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2],[1,0,1,2,1,0,1,2]),
  ((1,0,2,3),6,[1,0,1,2,0,1,0,1,0,2,1,0,1,0,1,2,0,1,0,1,0,2,1],[1,0,1,0,1,0]),
  ((1,0,2,3),8,[1,0,1,0,2,1,0,1,0,1,2,0,1,0,1,0,2,1,0,1,0,1,2],[1,0,1,2,1,0,1,2]),
  ((1,2,3,0),6,[0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,1,2,0,1,0,2,0,1],[0,1,0,1,0,1]),
  ((1,2,3,0),8,[0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,1,2,0,1,0,2,0,1],[0,2,0,1,0,2,0,1]),
  ((1,3,0,2),6,[0,2,0,2,0,1,0,1,0,2,0,2,0,1,0,2,1,0,2,0,1,0,2],[0,2,0,2,0,2]),
  ((1,3,0,2),8,[0,2,0,2,0,1,0,1,0,2,0,2,0,1,0,2,1,0,2,0,1,0,2],[0,1,0,2,0,1,0,2]),
  ((2,0,3,1),6,[1,2,1,2,1,0,1,0,1,2,1,2,1,0,1,2,0,1,2,1,0,1,2],[1,2,1,2,1,2]),
  ((2,0,3,1),8,[1,2,1,2,1,0,1,0,1,2,1,2,1,0,1,2,0,1,2,1,0,1,2],[1,0,1,2,1,0,1,2]),
  ((2,1,0,3),6,[0,1,0,2,1,0,1,0,1,2,0,1,0,1,0,2,1,0,1,0,1,2,0],[0,1,0,1,0,1]),
  ((2,1,0,3),8,[0,1,0,1,2,0,1,0,1,0,2,1,0,1,0,1,2,0,1,0,1,0,2],[0,1,0,2,0,1,0,2]),
  ((2,3,1,0),6,[1,0,1,0,1,2,1,2,1,0,1,0,1,2,1,0,2,1,0,1,2,1,0],[1,0,1,0,1,0]),
  ((2,3,1,0),8,[1,0,1,0,1,2,1,2,1,0,1,0,1,2,1,0,2,1,0,1,2,1,0],[1,2,1,0,1,2,1,0]),
  ((3,0,1,2),6,[2,1,2,1,2,0,2,0,2,1,2,1,2,0,2,1,0,2,1,2,0,2,1],[2,1,2,1,2,1]),
  ((3,0,1,2),8,[2,1,2,1,2,0,2,0,2,1,2,1,2,0,2,1,0,2,1,2,0,2,1],[2,0,2,1,2,0,2,1]),
  ((3,1,2,0),6,[0,2,0,1,2,0,2,0,2,1,0,2,0,2,0,1,2,0,2,0,2,1,0],[0,2,0,2,0,2]),
  ((3,1,2,0),8,[0,2,0,2,1,0,2,0,2,0,1,2,0,2,0,2,1,0,2,0,2,0,1],[0,2,0,1,0,2,0,1]),
  ((3,2,0,1),6,[2,0,2,0,2,1,2,1,2,0,2,0,2,1,2,0,1,2,0,2,1,2,0],[2,0,2,0,2,0]),
  ((3,2,0,1),8,[2,0,2,0,2,1,2,1,2,0,2,0,2,1,2,0,1,2,0,2,1,2,0],[2,1,2,0,2,1,2,0])]

def evens : List (List (Fin 3)) := [[],[0,1],[0,2],[1,0],[1,2],[2,0],[2,1],[0,1,0,2],[0,1,2,0],[0,1,2,1],[0,2,0,1],[0,2,1,0]]

def allW : List W := (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
  (List.finRange 4).flatMap fun c => (List.finRange 4).flatMap fun d =>
    if [a,b,c,d].Nodup then [(a,b,c,d)] else []

def Good (v : W) (s : Nat) (path poly : List (Fin 3)) : Prop :=
  ends start path = v ∧ (trace start path).length = 24 ∧ (trace start path).Nodup ∧
  (∀ w, w ∈ allW → w ∈ trace start path) ∧
  ends start poly = start ∧ (trace start poly).dropLast.length = s ∧
  (trace start poly).dropLast.Nodup ∧
  ∀ e, e ∈ pairs (trace start poly).dropLast →
    e ∈ pairs (trace start path) ∨ (e.2,e.1) ∈ pairs (trace start path)
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
instance (v s path poly) : Decidable (Good v s path poly) := by unfold Good; infer_instance

set_option maxRecDepth 20000 in
theorem certs_good : ∀ e, e ∈ certs → Good e.1 e.2.1 e.2.2.1 e.2.2.2 := by decide +kernel

theorem classify : ∀ v, v ∈ allW →
    (∃ w, w ∈ evens ∧ w.length % 2 = 0 ∧ ends start w = v) ∨
    ((∃ e, e ∈ certs ∧ e.1 = v ∧ e.2.1 = 6) ∧ ∃ e, e ∈ certs ∧ e.1 = v ∧ e.2.1 = 8) := by
  decide +kernel

theorem mem_allW : ∀ a b c d : Fin 4, [a,b,c,d].Nodup → (a,b,c,d) ∈ allW := by decide +kernel
end Lace

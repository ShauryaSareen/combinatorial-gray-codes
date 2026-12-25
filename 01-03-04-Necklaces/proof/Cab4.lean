import Dir4
import ZoneRing
/-! CAB is canonical and outside every repair zone (Agent 01's zone theorem, restated for run lists). -/
open DD Flux
open Opus03 (Valid strm tagL better)
namespace Board4
variable {n mm h : Nat} {hn : 0<n}
theorem saf_CAB (n17 : 17≤n) (o : n=2*mm+1) (h0 : 3≤h) (h1 : n=6*h+3) : Saf hn (wCAB (2*h)) := by
  have v : Valid n (wCAB (2*h)) := by unfold wCAB; vv4
  have s := Opus01.ext_CAB n h (2*h-4) (2*h-2) (2*h-1) (by omega) (by omega) h0 h1 (by omega) (by omega) (by omega)
  have e := stream_runS hn v
  refine ⟨v,?_⟩
  rw [←e]
  exact s.safe
end Board4

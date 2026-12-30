import Chunk
/-! Direct Hamilton-cycle certificates, checked per index in chunks. No switches, no Perm tests. -/
namespace CycleCert
open DD Check Flux Chunk

theorem routeIdx {V U : Type} {E : V → V → Prop} (f : U → V) : ∀ (x : U) (t : List U),
    (∀ i (h : i+1 < (x::t).length), E (f (x::t)[i]) (f (x::t)[i+1])) →
    Route E (f x) ((x::t).map f) (f ((x::t).getLast (by simp)))
| x, [], _ => by simpa using Route.one (f x)
| x, y::t, h => by
    have r := routeIdx f y t (fun i hi => by simpa using h (i+1) (by simp at hi ⊢; omega))
    have e : E (f x) (f y) := by simpa using h 0 (by simp)
    have j := Route.join (Route.one (f x)) e r
    simpa using j

def stepAt (hn : 0<n) (S : List Nat) (i : Nat) : Bool := edgeOK hn (S.getD i 0, S.getD (i+1) 0)

theorem adjOf {hn : 0<n} {a b : Nat} (h : edgeOK hn (a,b) = true) : OrbAdj hn (bits n a) (bits n b) := by
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
  refine ⟨0,i,?_⟩
  rw [rot_nil]
  exact (oneEdge n).2 (of_decide_eq_true (by simpa using z))

theorem cycleCert {n r m : Nat} {hn : 0<n} {S : List Nat} (sz : 3 ≤ S.length)
    (nd : ∀ i, i < S.length → nodupAt S i = true)
    (v : ∀ i, i < S.length → validAt hn r S i = true)
    (mk : maskOK hn S m = true) (cv : ∀ i, i < 2^n → coverAt n r m i = true)
    (adj : ∀ i, i < S.length - 1 → stepAt hn S i = true)
    (close : edgeOK hn (S.getD (S.length-1) 0, S.getD 0 0) = true) : BandCycle hn r := by
  have sp := spans (nodup_of nd) (all_of v) (cover_of mk cv)
  obtain ⟨x,t,rfl⟩ : ∃ x t, S = x::t := by
    cases S with
    | nil => simp at sz
    | cons x t => exact ⟨x,t,rfl⟩
  have rt := routeIdx (E:=OrbAdj hn) (bits n) x t (by
    intro i hi
    have w := adj i (by simp at hi ⊢; omega)
    have a := adjOf w
    rwa [getD_mem (by omega),getD_mem (by omega)] at a)
  refine ⟨(x::t).map (bits n),by simpa using sz,sp,bits n x,_,rt,?_⟩
  have c := adjOf close
  rw [getD_mem (by simp),getD_mem (by simp)] at c
  simpa [List.getLast_eq_getElem] using c
end CycleCert

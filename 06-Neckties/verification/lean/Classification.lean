import Obstruction
import Fixed
namespace Eight
open Halves DD
/-- An instance records raw binary words, one-bit steps and the orbit relation. -/
structure Instance where
  W : Type
  edge : W → W → Prop
  rel : W → W → Prop
def Instance.path (q : Instance) :=
  ∃ s, s.Nodup ∧ Walk q.edge s ∧ Transversal (fun x => x∈s) q.rel
def Instance.cyclic (q : Instance) :=
  ∃ s u v, s.Nodup ∧ Transversal (fun x => x∈s) q.rel ∧
      Route q.edge u s v ∧ q.edge v u
def pairModel {W : Type} (T : W → W → Prop) (N : W → W) : Instance :=
  ⟨W × W,Halves.edge T,equiv N⟩
/-- Choose the coordinate representation by half length m.
The two halves are written in matched order. -/
def paired : Nat → Instance
| 0 => pairModel (W:=Unit) (fun _ _ => False) id
| 1 => pairModel (fun a b : Bool => a≠b) (!·)
| m+2 =>
  let q := cube (m/2)
  if m%2=0 then pairModel (BitStep q.step) (more q.neg)
  else pairModel (BitStep (BitStep q.step)) (more (more q.neg))

def problem (m : Nat) : Nat → Instance
| 0 => paired m
| f+1 => let q := extra m f; ⟨q.W,q.step,RC q⟩

theorem cycleOfPairs (m : Nat) (big : 3≤m) (odd : m%2=1) :
    (problem m 0).cyclic := by
  match m with
  | 0|1 => omega
  | m+2 =>
    simp only [problem,paired,if_neg (show ¬m%2=0 by omega)]
    exact evenNeckties (m/2)

theorem classification (m f : Nat) (pos : 0<2*m+f) :
    (problem m f).path ↔ 0<f ∨ m%2=1 := by
  cases f with
  | succ f => exact iff_of_true (withFixed m f) (.inl (by omega))
  | zero =>
    match m with
    | 0 => omega
    | 1 => exact iff_of_true twoBits (.inr rfl)
    | m+2 =>
      by_cases p : m%2=0
      · refine iff_of_false ?_ (by omega)
        simp only [problem,paired,if_pos p]
        exact forbidden (m/2)
      have h : (m+2)%2=1 := by omega
      obtain ⟨s,_,_,a,b,c,_⟩ := cycleOfPairs (m+2) (by omega) h
      exact iff_of_true ⟨s,a,c.walk,b⟩ (.inr h)

theorem neckties (n : Nat) (pos : 0<n) :
    (problem (n/2) (n%2)).path ↔ n%4≠0 := by
  rw [classification _ _ (by omega)]
  omega

theorem cyclicNeckties (n : Nat) (big : 6≤n) (rem : n%4=2) :
    (problem (n/2) (n%2)).cyclic := by
  rw [show n%2=0 by omega]
  exact cycleOfPairs _ (by omega) (by omega)
end Eight

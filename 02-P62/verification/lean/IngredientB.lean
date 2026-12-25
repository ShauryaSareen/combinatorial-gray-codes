import Fibre
namespace P62
set_option maxHeartbeats 2000000
variable {i j r x N : Nat}
def unitV (r x a b : Nat) : Int := if r=a ∧ x=b then 1 else 0
def zeroV (_ _ : Nat) : Int := 0
def zeroW (_ : Nat) : Int := 0
def mark (i a : Nat) := hit a i

theorem rowLabel (p : 0<i) (q : i≤N) (r : Nat) : row N r zeroV (mark i)=1 := by
  have e : ∀ x, pre r zeroV (mark i) x = if i<x then 1 else 0 := by
    intro x
    induction x with
    | zero => simp [pre]
    | succ x ih =>
      rw [pre,ih];unfold zeroV mark hit
      repeat' first | split | omega
  unfold row run;rw [e,e];unfold zeroV;repeat' first | split | omega

theorem rowVertex (a : 0<x) (b : x≤N+1) (s r : Nat) :
    row N s (unitV r x) zeroW = hit s r := by
  have e : ∀ i, pre s (unitV r x) zeroW i = if r=s ∧ x<i then 1 else 0 := by
    intro i;induction i with
    | zero => simp [pre]
    | succ i ih =>
      rw [pre,ih];unfold unitV zeroW
      repeat' first | split | omega
  unfold row run;rw [e,e];unfold unitV hit
  repeat' first | split | omega

theorem visits (a : 0<x) (b : x≤N+1) (c : 0<r) (d : r≤N) (L : List Op) :
    due N 0 N L (unitV r x) zeroW = 1 := by
  have z : changeBy L zeroW=0 := by
    induction L with
    | nil => rfl
    | cons o l ih =>
      simp only [changeBy,List.map_cons,List.sum_cons] at *
      rw [ih];simp [costOp,zeroW]
  have e : ∀ s, bill N (unitV r x) zeroW s = if r≤s then 1 else 0 := by
    intro s;induction s with
    | zero => rw [bill,if_neg (by omega)]
    | succ s ih =>
      rw [bill,ih,rowVertex a b];unfold hit zeroW
      repeat' first | split | omega
  unfold due;rw [z,e,e];unfold zeroW
  repeat' first | split | omega

def turns (N i s : Nat) : Int :=
  if N%2=i%2 then (if i≤s then 1 else 0)+(if 1<i ∧ i≤s+1 then 1 else 0) else 0

theorem turnsInc (p : 0<i) (N s : Nat) :
    turns N i (s+1)=turns N i s + mark i (turn N (s+1)) := by
  unfold turns turn mark hit
  by_cases g : i=s+1
  · subst i;repeat' first | omega | split
  by_cases h : i=s+2
  · subst i;repeat' first | omega | split
  rw [show (if i≤s+1 then (1:Int) else 0)=(if i≤s then 1 else 0) by split <;> split <;> omega,
    show (if 1<i ∧ i≤s+1+1 then (1:Int) else 0)=(if 1<i ∧ i≤s+1 then 1 else 0) by
      split <;> split <;> omega]
  rw [if_neg (show (if (s+1)%2≠N%2 then s+1+1 else s+1)≠i by split <;> omega)];omega

theorem counts (p : 0<i) (q : i≤N) (L : List Op) :
    due N 0 N L zeroV (mark i) =
      (N:Int)+1-piece N 0 N i-hit N i+2*score i L := by
  have e : ∀ s, bill N zeroV (mark i) s = (s:Int)+turns N i s := by
    intro s;induction s with
    | zero => simp [bill,turns,show ¬i≤0 by omega,show ¬(1<i ∧ i≤1) by omega]
    | succ s ih =>
      rw [bill,ih,rowLabel p q,turnsInc p];omega
  have z : changeBy L (mark i) = score i L := rfl
  rw [due,z,e,bill.eq_1,turn,if_neg (by simp : ¬N%2≠N%2)]
  have h : turns N i N = 1-piece N 0 N i := by
    unfold turns piece alt hit
    rw [if_pos (show 0<i ∧ i≤N from ⟨p,q⟩),if_pos q]
    repeat' first | omega | split
  rw [h];unfold mark;omega

def Hamilton (N : Nat) (w : Cost) :=
  Path N N (N+1) 1 (if N%2=0 then N+1 else 1) w ∧
  ∀ r x, 1≤r → r≤N → 1≤x → x≤N+1 → w (unitV r x) zeroW = 1

theorem ham {L : List Op} (p : 0<N) (h : Fits N N 0 L) : Hamilton N (due N 0 N L) := by
  have b := h.build (Nat.le_refl N)
  have t := (b.resolve_left (by omega)).2.rev
  rw [entry,if_pos (by omega : (N+1)%2≠N%2),
    show entry N (0+1)=(if N%2=0 then N+1 else 1) by unfold entry;split <;> split <;> omega] at t
  exact ⟨t,fun r x u v f g => visits f g u v L⟩

/-- Two paths in the actual N by N+1 insertion array with exact counts.
Here N=n-1. No search, table-correctness or geometric premises. -/
theorem ingredientB (h : 7≤N) (jl : 1≤j) (ju : j≤N) :
    ∃ U V, Hamilton N U ∧ Hamilton N V ∧
      ∀ i, 1≤i → i≤N → U zeroV (mark i) + V zeroV (mark i) = 2*((N:Int)+1)-2*hit j i := by
  obtain ⟨l,m,p,q,f⟩ := schedule h jl ju
  refine ⟨_,_,ham (by omega) p,ham (by omega) q,?_⟩
  intro i a b
  rw [counts a b,counts a b]
  have g := f i a
  dsimp only at g
  omega
end P62

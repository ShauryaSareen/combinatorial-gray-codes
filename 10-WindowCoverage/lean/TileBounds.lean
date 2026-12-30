import Weight
import OneWindow
namespace Line.Gap
open Finite

def threshold (q h : Nat) := 64+cutoff q h + h
def den (q r : Nat) := (r+1)*q^r
def low (q r T : Nat) := q*T-2*q^r
def base (q r h : Nat) := (r+h)*q^(r+1)
def slack (q r : Nat) := 15*(r+1)^2*q^r

theorem lowBound (q r h B E k T : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) (kr : r<k)
    (opt : Minimum q r h T) (walk : Covers q k (k+h-1) B E) :
    low q r T*q^k ≤ base q r h*(E+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, k=r+(m+1) := ⟨k-r-1,by omega⟩
  have l := lower _ _ _ _ _ _ _ hq hh opt walk
  have a := Nat.mul_le_mul_left (q^(r+1)) l
  simp only [Nat.pow_succ] at a
  unfold low base
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add,Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
  grind

theorem sizes (T R A U V Q t : Nat) (t0 : 0<t) (r0 : 0<R)
    (tr : T ≤ R*A) (gu : R*t*U ≤ (t+6*R)*Q) (gv : t^3*V ≤ Q) :
    t*R*(U*T+V*(R*A)) ≤ (t*T+7*R^2*A)*Q := by
  have gv' : t*V ≤ Q := Nat.le_trans (Nat.mul_le_mul_right V
    (by simpa using Nat.pow_le_pow_right t0 (show 1 ≤ 3 by decide))) gv
  have a := Nat.mul_le_mul_right T gu
  have b := Nat.mul_le_mul_right (R^2*A) gv'
  have c := Nat.mul_le_mul_left (6*R*Q) tr
  grind

theorem overhead (t s W R A T Q : Nat) (t0 : 0<t) (r0 : 0<R)
    (tr : T ≤ R*A) (small : t*(2*W) ≤ s) :
    (t*T+7*R^2*A)*Q*(s+2*W) ≤ (t*T+15*R^2*A)*(Q*s) := by
  have e : T ≤ R^2*A := Nat.le_trans tr (Nat.mul_le_mul_right _
    (by simpa using Nat.pow_le_pow_right r0 (show 1 ≤ 2 by decide)))
  have a := Nat.mul_le_mul_right (2*W*Q) (Nat.mul_le_mul_left t e)
  have b := Nat.mul_le_mul_right (7*R^2*A*Q*(2*W)) t0
  have c := Nat.mul_le_mul_left (8*R^2*A*Q) small
  grind

theorem smallSetups (q r h s t : Nat) (hq : 2 ≤ q) (ht : threshold q h ≤ t)
    (rt : r+1 ≤ t) (st : t ≤ s) (ts : s ≤ t+1) :
    t*(2*(r+t+s+h-1)) ≤ q^s := by
  unfold threshold at ht
  have z : t*(2*(r+t+s+h-1)) ≤ t*(8*t) := Nat.mul_le_mul_left _ (by omega)
  have a : t*(8*t) ≤ (t+1)^3 := by
    have := Nat.mul_le_mul_right (t*t) (show 8≤t by omega)
    grind
  have b : (t+1)^3 ≤ 2^t := by
    obtain ⟨i,rfl⟩ : ∃ i, t=i+32 := ⟨t-32,by omega⟩
    clear ht rt st ts z a
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i.succ+32=i+32+1 by omega,Nat.pow_succ 2]
      have v := Nat.pow_le_pow_left (show 8*(i+32+1+1) ≤ 9*(i+32+1) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at v
      omega
  exact Nat.le_trans z (Nat.le_trans a (Nat.le_trans b (Nat.le_trans
    (Nat.pow_le_pow_left hq t) (Nat.pow_le_pow_right (by omega) st))))

theorem highBound (q r h t s B T : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (ht : threshold q h ≤ t) (rt : r+1 ≤ t) (st : t ≤ s) (ts : s ≤ t+1)
    (hb : r+t+s ≤ B) (opt : Minimum q r h T) :
    ∃ E, Covers q (r+t+s) (r+t+s+h-1) B E ∧
    t*den q r*E ≤ (t*T + slack q r)*q^(r+t+s) := by
  classical
  have tt := ht
  unfold threshold at tt
  obtain ⟨D,d,v,g,u⟩ := Sample.lemma10 q r t hq (by omega)
  let P := fun w => wt w + r+(h-1)+s ≤ B
  let U := keep D P
  let V := keep D (fun w => ¬P w)
  have val (w : W) (e : w ∈ U++V) : words q t w := by
    apply v
    rcases List.mem_append.mp e with e|e <;> exact ((kept _ _ _).mp e).1
  have hit : Hits q r t (U++V) := by
    intro y l
    obtain ⟨a,w,b,hw,rfl⟩ := g _ l
    refine ⟨a,w,b,?_,rfl⟩
    simp [U,V,hw]
    exact Classical.em _
  have rareV := rare (D:=V) h q t hq (by omega) (distinct d _)
    (fun w hw => v w ((kept _ _ _).mp hw).1) (by
      intro w hw
      have e : ¬ P w := ((kept _ _ _).mp hw).2
      unfold P at e
      omega)
  obtain ⟨E,walk,e⟩ := upper _ _ _ _ _ _ _ hq hh hb opt U V val
    (fun _ hw => ((kept _ _ _).mp hw).2) hit
  have ul : U.length ≤ D.length := List.length_filter_le _ _
  obtain ⟨T',⟨⟨L,c,l⟩,_⟩,h0⟩ := minimum_exists q r h hq hh
  have tr := Nat.le_trans (opt.2 _ c) (Nat.le_trans (Nat.le_of_eq l) h0)
  have z := sizes _ _ _ U.length V.length (q^t) t (by omega) (by omega) tr
    (Nat.le_trans (Nat.mul_le_mul_left _ ul) u) rareV
  have a := Nat.mul_le_mul_left (t*den q r) e
  have b := Nat.mul_le_mul_right (q^r*(q^s+2*(r+t+s+h-1))) z
  have o := Nat.mul_le_mul_left (q^r) (overhead t _ _ _ _ _ (q^t)
    (by omega) (by omega) tr (smallSetups q r h s t hq ht rt st ts))
  refine ⟨E,walk,?_⟩
  rw [Nat.pow_add,Nat.pow_add]
  unfold den at a ⊢
  unfold slack
  grind
end Line.Gap
#print axioms Line.Gap.lowBound
#print axioms Line.Gap.highBound

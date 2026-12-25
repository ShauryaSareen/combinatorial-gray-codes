import Factor
import Bridge

namespace PrimeTracks
open Tracks Gray06D Gray06E Gray06F Multiplier
variable {p k n N P x y i : Nat} {a : Nat → Nat} {b : Nat → Bool}

theorem faithful (hN : 0<N) (per : Per b N) (na : ¬Periodic N b)
    (h : ∀ t, b (t+x)=b (t+y)) : x%N=y%N := by
  let d := diff N x y
  have hd : Per b d := by
    intro t
    let v := diff N t y
    have v1 : (v+y)%N=t%N := difference hN _ _
    have v2 : (d+y)%N=x%N := difference hN _ _
    have u : (t+d)%N=(v+x)%N := by
      rw [←Nat.mod_add_mod,←v1,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm y d,
          ←Nat.add_mod_mod,v2,Nat.add_mod_mod]
    exact (move per u).trans ((h v).trans (move per v1))
  have e : d%N=0 := by
    by_cases z : d%N=0
    · exact z
    refine False.elim (na ⟨d%N,by omega,Nat.mod_lt d hN,?_⟩)
    intro t
    exact (move per (Nat.add_mod_mod t d N)).trans (hd t)
  have u : (d+y)%N=x%N := difference hN _ _
  rw [←Nat.mod_add_mod,e,Nat.zero_add] at u
  exact u.symm

theorem head_one (hN : 0<N) (per : Per b N) (tile : Tiles n a b)
    (hi : i<n) (hx : a i%N=x%N) : heads n N a x=1 := by
  obtain ⟨l,_,hl,_⟩ := tile 0
  apply Eq.trans _ (cntOne hi)
  apply cntEq
  intro j hj
  have e : a j%N=x%N ↔ i=j := by
    constructor
    · intro h
      exact collide hN per tile hi hj (D:=0)
        (by rw [Nat.zero_add];exact h.trans hx.symm) hl hl
    rintro rfl;exact hx
  simp only [e]

theorem sands (hp : PrimeDiv p) (k : Nat) : Sands p k := by
  intro N a b hN per tile
  by_cases ex : Periodic N b
  · exact .inl ex
  right
  let n := p^k*p
  have tot := total per a n
  rw [cntEq (g:=fun _ => 1) (fun i _ => tile_eq.mp tile i),cntConst,Nat.mul_one] at tot
  have div : p∣N := Nat.dvd_trans (Nat.dvd_mul_left p (p^k)) ⟨_,tot⟩
  let s := N/p
  have ps : p*s=N := Nat.mul_div_cancel' div
  have hs : 0<s := by
    by_cases z : s=0
    · rw [z,Nat.mul_zero] at ps;omega
    exact Nat.pos_of_ne_zero z
  have sl := Nat.mul_lt_mul_of_pos_right hp.1 hs
  rw [Nat.one_mul,ps] at sl
  refine ⟨s,hs,sl,?_⟩
  let H := heads n N a
  have ph : Per H N := by intro t;simp [H,heads]
  have le (x) : H x ≤ H (x+s) := by
    by_cases pos : 0<H x
    · obtain ⟨i,hi,hx⟩ := (hits x a).mp pos
      obtain ⟨j,hj,h⟩ := translated hp hN per tile ps hi
      have e := faithful hN per ex h
      have hy : a j%N=(x+s)%N := by rw [←e,Nat.add_comm s];exact Nat.add_mod_eq_add_mod_right _ hx
      exact Nat.le_of_eq ((head_one hN per tile hi hx).trans (head_one hN per tile hj hy).symm)
    omega
  intro t
  have e := cntStrict (f:=H) (g:=fun x => H (x+s)) (fun x _ => le x)
    (cntShift ph s).symm _ (Nat.mod_lt t hN)
  change H (t+s)=H t
  rw [←modPer ph (t+s),←Nat.mod_add_mod,modPer ph,←modPer ph t]
  exact e.symm

theorem upper (hp : PrimeDiv p) (po : p%2=1) (C : Code (p^k*p) P) :
    P + 2^(p^k) ≤ 2^(p^k*p) :=
  primePowerUpper hp po (reducedFactor hp k) C

theorem fromTour (hp : PrimeDiv p) (po : p%2=1)
    {u : Nat} (hu : u<p^k*p) (unit : Nat.Coprime u (p^k*p))
    {T : List Nat} (perm : T.Perm (representatives (ring (p^k*p)) (free (ring (p^k*p)))))
    (ne : T≠[]) (lift : Lift (ring (p^k*p)) T u) :
    Optimum (p^k*p) (2^(p^k*p)-2^(p^k)) := by
  have pos : 0<p := by have := hp.1;omega
  have hn : 1<p^k*p := Nat.lt_of_lt_of_le hp.1 (Nat.le_mul_of_pos_left p (Nat.pow_pos pos))
  exact optimumPower hp po (sands hp k) hn hu unit perm ne lift
end PrimeTracks
#print axioms PrimeTracks.sands
#print axioms PrimeTracks.upper
#print axioms PrimeTracks.fromTour

import GenericActive
/-!
General slicing for the mixed-prime setting of Theorem 2.
The proof works for every factor q coprime to the number of heads.
All slices are parameterized along step q. This parameterization keeps
the head offsets a on each slice. It never acts on observed rows.
-/
namespace Multiplier
variable {q M n : Nat} {a : Nat → Nat} {b : Nat → Bool}

theorem sliced (hM : 0<M) (hq : 0<q) (cop : q.Coprime n)
    (per : Per b (q*M)) (tile : Tiles n a b) (z : Nat) :
    Tiles n a (fun t => b (z+q*t)) := by
  intro t
  simpa only [Nat.mul_add,←Nat.add_assoc] using
    dilate (Nat.mul_pos hq hM) cop hq per tile (z+q*t)

theorem slicedPer (per : Per b (q*M)) (z : Nat) :
    Per (fun t => b (z+q*t)) M := by
  intro t
  dsimp only
  rw [Nat.mul_add,←Nat.add_assoc,per]

theorem slice_card (hM : 0<M) (hq : 0<q) (cop : q.Coprime n)
    (per : Per b (q*M)) (tile : Tiles n a b) (z : Nat) :
    n * Net.sum (fun t => (b (z+q*t)).toNat) M = M := by
  have r := tile_eq.mp (sliced hM hq cop per tile z)
  have c := Net.total (n:=M) (fun i _ => r i)
  rw [circ_total (slicedPer per z) a,Nat.mul_one] at c
  exact c

theorem injectTile (hM : 0<M) (per : Per b M) (tile : Tiles n a b)
    {i j : Nat} (hi : i<n) (hj : j<n) (h : a i%M=a j%M) : i=j := by
  obtain ⟨l,_,hl,_⟩ := tile 0
  rw [Nat.zero_add] at hl
  cases M with
  | zero => omega
  | succ M =>
    let t := a l + M*a i
    have e : b (t+a i)=true := by
      rw [show t+a i = a l + (M+1)*a i by unfold t;rw [Nat.succ_mul,Nat.add_assoc],mulPer per]
      exact hl
    have f : b (t+a j)=true := by
      rw [←modPer per (t+a j), Nat.add_mod t,←h,←Nat.add_mod,modPer per]
      exact e
    obtain ⟨_,_,_,uniq⟩ := tile t
    exact (uniq i hi e).symm.trans (uniq j hj f)

theorem slice_injective (hM : 0<M) (hq : 0<q) (cop : q.Coprime n)
    (per : Per b (q*M)) (tile : Tiles n a b)
    {i j : Nat} (hi : i<n) (hj : j<n) (h : a i%M=a j%M) : i=j :=
  injectTile hM (slicedPer per 0) (sliced hM hq cop per tile 0) hi hj h

end Multiplier
#check @Multiplier.sliced
#check @Multiplier.slice_card
#check @Multiplier.slice_injective
#print axioms Multiplier.sliced
#print axioms Multiplier.slice_card
#print axioms Multiplier.slice_injective

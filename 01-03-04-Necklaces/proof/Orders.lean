import Narrow
open DD
namespace DDOrder
variable {k : Nat} {x y : W}

/-- Moving the final 1 to the front reverses the rank comparison. -/
theorem reverse_lt (px : Per x (k+1)) (py : Per y (k+1))
    (sx : Small x) (sy : Small y) (a : Nonzero x) (b : Nonzero y) :
    x ≺ y ↔ R y k ≺ R x k := by
  have l := sx.last px a
  have r := sy.last py b
  constructor
  · intro h
    apply (eq1 l r).down (oneP l)
    rwa [rr,rr,show R x (k+1)=x from px,show R y (k+1)=y from py]
  intro h
  have u := (eq1 r l).shrink (oneP r) h
  rwa [rr,rr,show R x (k+1)=x from px,show R y (k+1)=y from py] at u

/-- Increasing first occurrences and decreasing last occurrences give the
same consecutive classes among nonzero necklaces, before any repair. -/
theorem bridge (px : Per x (k+1)) (py : Per y (k+1)) (a : Nonzero x) (b : Nonzero y) :
    Next (k+1) x y ↔ OriginalNext (k+1) (R x k) (R y k) := by
  constructor
  · intro h
    have l := h.sx.last px a
    have r := h.sy.last py b
    refine ⟨h.pos,px.rot k,py.rot k,h.sx.top px a,h.sy.top py b,
      (reverse_lt px py h.sx h.sy a b).mp h.lt,?_⟩
    intro z p big u v
    have nz := nzAbove u
    have m := big.head nz
    apply h.gap _ (p.rot 1) (big.bottom p nz)
    · have q := (eq1 m l).shrink (oneP m) v
      rwa [rr,show R x (k+1)=x from px] at q
    have q := (eq1 r m).shrink (oneP r) u
    rwa [rr,show R y (k+1)=y from py] at q
  intro h
  have w := translate h (b.rot py (by omega))
  rwa [rr,rr,show R x (k+1)=x from px,show R y (k+1)=y from py] at w

theorem edge_iff (px : Per x (k+1)) (py : Per y (k+1)) :
    Edge x y (k+1) ↔ Edge (R x k) (R y k) (k+1) := by
  refine ⟨fun h => rotate_one px py h k,fun h => ?_⟩
  have w := rotate_one (px.rot k) (py.rot k) h 1
  rwa [rr,rr,show R x (k+1)=x from px,show R y (k+1)=y from py] at w

/-- The equivalence keeps the legality test, including at composite lengths. -/
theorem legal (px : Per x (k+1)) (py : Per y (k+1)) (a : Nonzero x) (b : Nonzero y) :
    (Next (k+1) x y ∧ Edge x y (k+1)) ↔
    (OriginalNext (k+1) (R x k) (R y k) ∧ Edge (R x k) (R y k) (k+1)) :=
  and_congr (bridge px py a b) (edge_iff px py)

theorem ranks (hn : 0<k+1) (u v : Word (k+1))
    (su : Minimum hn u) (sv : Minimum hn v)
    (a : Nonzero (stream hn u)) (b : Nonzero (stream hn v)) :
    Maximum hn (rot hn u k) ∧ Maximum hn (rot hn v k) ∧
    (rank hn u < rank hn v ↔ rank hn (rot hn v k) < rank hn (rot hn u k)) := by
  have p := periodic hn u
  have q := periodic hn v
  have s := min_iff.mp su
  have t := min_iff.mp sv
  rw [max_iff,max_iff,stream_rot,stream_rot]
  refine ⟨s.top p a,t.top q b,?_⟩
  unfold rank
  rw [stream_rot,stream_rot,rank_lt p q hn,rank_lt (q.rot k) (p.rot k) hn]
  exact reverse_lt p q s t a b
end DDOrder
#print axioms DDOrder.bridge
#print axioms DDOrder.legal
#print axioms DDOrder.ranks

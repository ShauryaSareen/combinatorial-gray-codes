import Orders
open DD BandFlow
namespace DDOrder
variable {k : Nat}

/-- At the level of necklace edges, the unrepaired legal consecutive graphs
agree in the two rank conventions. Vertices are represented by the minima. -/
theorem quotient (hn : 0<k+1) {x y : Word (k+1)}
    (a : Nonzero (stream hn x)) (b : Nonzero (stream hn y)) :
    (Next (k+1) (stream hn x) (stream hn y) ∧ OrbAdj hn x y) ↔
    (OriginalNext (k+1) (stream hn (rot hn x k)) (stream hn (rot hn y k)) ∧
       OrbAdj hn (rot hn x k) (rot hn y k)) := by
  rw [stream_rot,stream_rot]
  apply and_congr (bridge (periodic hn x) (periodic hn y) a b)
  exact ⟨fun h => moveAdj h (rep_rot k) (rep_rot k),
          fun h => moveAdj h (rep_rot k).symm (rep_rot k).symm⟩
end DDOrder
#print axioms DDOrder.quotient

import Literal
/-! Exact obstruction to a boundary with common stabilizer-fixed residual digits.
For an upward transition the smaller word must have even sum, for a downward
transition it must have odd sum. The latter is possible precisely in the
absence of both exceptional cases. -/
namespace W1
open Classical
variable {n q : Nat} {x y : W n}

theorem interface_iff {G : Wheel n} (vx : V n 1 x) (vy : V n 1 y)
    (u : Up x y) (o : q%2=1) (p : Nat) :
    (∃ z, Port G (supp x) x z q ∧ Port G (supp y) y z q ∧ wt (plus z x)%2=p%2) ↔
    (Flat x ∨ MonoSupport G y → p%2=0) := by
  refine ⟨?_,common vx vy u o p⟩
  rintro ⟨z,s,t,r⟩ e
  rw [wPlus] at r
  have diff := wtUp u
  obtain ⟨i,a,_⟩ := u
  have xi : x i=0 := by have := (vy i).1;omega
  have yi : y i=1 := by omega
  have zi : z i=0 := byContradiction (fun ne => (s.1 i).2 ne xi)
  rcases e with f|m
  · have ex : x=K 0 := funext (fun j => (f j i).trans xi)
    have ez : z=K 0 := funext (fun j => byContradiction (fun ne => (s.1 j).2 ne (congrFun ex j)))
    simp [ex,ez,wtK] at r;omega
  have ez : z=K 0 := by
    funext j
    apply byContradiction;intro ne
    obtain ⟨a,g,l⟩ := m i j (by omega) ((t.1 j).2 ne)
    exact ne (by rw [←l,t.2.1 a g,zi];rfl)
  obtain ⟨H,inc,sur⟩ := G.sub y
  have ey : y=mark (H.Orb i) 1 := by
    funext j
    by_cases k : H.Orb i j
    · rw [mark,if_pos k]
      obtain ⟨b,rfl⟩ := k
      obtain ⟨l,g,d⟩ := inc b
      rw [d,g,yi]
    rw [mark,if_neg k]
    apply byContradiction;intro ne
    obtain ⟨a,g,l⟩ := m i j (by omega) ne
    obtain ⟨b,d⟩ := sur _ g
    exact k ⟨b,by rw [d,l]⟩
  rw [ey,wtMark,H.sz,Nat.mul_one] at diff
  simp [ez,wtK] at r
  have := H.odd
  omega
end W1

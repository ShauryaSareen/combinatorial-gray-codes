import Parallel
namespace P62
set_option maxHeartbeats 4000000
def seedA : P := [4,3,2,1]
def seedB : P := [3,3,1,1]
theorem seed : ∃ f, Duo 4 seedA seedB seedB seedA 12 f ∧ ∀ z, legal 4 z → f z=1 := by
  have h0 := Duo.one (Swap.before (x:=4) (Swap.across (n:=2) (x:=2) (p:=[2, 1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide)) (Swap.across (n:=3) (x:=2) (p:=[3, 1, 1]) (by decide) (by decide) (by decide)).rev
  have h1 := Duo.one (Swap.across (n:=3) (x:=3) (p:=[2, 2, 1]) (by decide) (by decide) (by decide)).rev (Swap.after (x:=2) (Swap.across (n:=2) (x:=2) (p:=[1, 1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide))
  have h2 := Duo.one (Swap.across (n:=3) (x:=2) (p:=[2, 2, 1]) (by decide) (by decide) (by decide)).rev (Swap.across (n:=3) (x:=2) (p:=[2, 1, 1]) (by decide) (by decide) (by decide))
  have h3 := Duo.one (Swap.across (n:=3) (x:=1) (p:=[2, 2, 1]) (by decide) (by decide) (by decide)).rev (Swap.before (x:=3) (Swap.across (n:=2) (x:=1) (p:=[1, 1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide))
  have h4 := Duo.one (Swap.after (x:=1) (Swap.across (n:=2) (x:=1) (p:=[2, 1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide)) (Swap.across (n:=3) (x:=2) (p:=[1, 1, 1]) (by decide) (by decide) (by decide)).rev
  have h5 := Duo.one (Swap.after (x:=1) (Swap.after (x:=1) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide)) (by decide) (by decide)) (Swap.after (x:=2) (Swap.after (x:=1) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  have h6 := Duo.one (Swap.after (x:=1) (Swap.across (n:=2) (x:=1) (p:=[1, 1]) (by decide) (by decide) (by decide)) (by decide) (by decide)) (Swap.across (n:=3) (x:=2) (p:=[1, 2, 1]) (by decide) (by decide) (by decide))
  have h7 := Duo.one (Swap.after (x:=1) (Swap.across (n:=2) (x:=2) (p:=[1, 1]) (by decide) (by decide) (by decide)) (by decide) (by decide)) (Swap.across (n:=3) (x:=3) (p:=[1, 2, 1]) (by decide) (by decide) (by decide))
  have h8 := Duo.one (Swap.after (x:=1) (Swap.before (x:=3) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (Swap.before (x:=4) (Swap.after (x:=1) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide)) (by decide) (by decide))
  have h9 := Duo.one (Swap.across (n:=3) (x:=1) (p:=[3, 2, 1]) (by decide) (by decide) (by decide)) (Swap.before (x:=4) (Swap.across (n:=2) (x:=1) (p:=[1, 1]) (by decide) (by decide) (by decide)) (by decide) (by decide))
  have h10 := Duo.one (Swap.across (n:=3) (x:=2) (p:=[3, 2, 1]) (by decide) (by decide) (by decide)) (Swap.before (x:=4) (Swap.across (n:=2) (x:=2) (p:=[1, 1]) (by decide) (by decide) (by decide)) (by decide) (by decide))
  have h11 := Duo.one (Swap.before (x:=3) (Swap.before (x:=3) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)).rev (by decide) (by decide)) (by decide) (by decide)) (Swap.before (x:=4) (Swap.before (x:=3) (Swap.across (n:=1) (x:=1) (p:=[1]) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  refine ⟨_,(((((((((((h0.join h1).join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11),?_⟩
  intro z h
  cases z
  · simp [legal] at h
  rename_i a z
  cases z
  · simp [legal] at h
  rename_i b z
  cases z
  · simp [legal] at h
  rename_i c z
  cases z
  · simp [legal] at h
  rename_i d z
  cases z
  case cons => simp [legal] at h
  simp [legal] at h
  obtain rfl : d=1 := by omega
  have ha : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have hb : b=1 ∨ b=2 ∨ b=3 := by omega
  have hc : c=1 ∨ c=2 := by omega
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl <;> decide +kernel

def fact : Nat → Nat
| 0 => 1
| n+1 => fact n * (n+1)

theorem parallel (n : Nat) (h : 4≤n) :
    ∃ p q k f, Duo n p q q p k f ∧ k%2=0 ∧ 2*k=fact n ∧ ∀ z, legal n z → f z=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases g : n=3
    · subst n
      obtain ⟨f,u,v⟩ := seed
      exact ⟨_,_,_,f,u,rfl,rfl,v⟩
    obtain ⟨p,q,k,f,m,e,c,z⟩ := ih (by omega)
    obtain ⟨w,t,d⟩ := m.lift true
    rw [advance,if_pos e] at t
    refine ⟨_,_,_,_,t,by rw [Nat.mul_mod,e];simp,by rw [←Nat.mul_assoc,c,fact],?_⟩
    rintro (_|⟨i,y⟩) a
    · contradiction
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at a
    exact (d i y a.1.1 a.1.2).trans (z y a.2)
end P62

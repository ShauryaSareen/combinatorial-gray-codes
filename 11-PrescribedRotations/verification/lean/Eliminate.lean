import Ladder
import Reserve
open DD Flux BandFlow Spectral
namespace Ladder
variable {V : Type}
abbrev Form (V : Type) := (V → Int) → Int
def lin (p : Form V) := ∀ (c d : Int) (u v : V → Int),
  p (fun x => c*u x - d*v x) = c*p u - d*p v
def within (L : List V) (u : V → Int) := ∀ x, x∉L → u x=0

theorem dependent (L : List V) (nd : L.Nodup) (Q : List (Form V)) (all : ∀ q∈Q, lin q)
    (less : Q.length<L.length) :
    ∃ u : V → Int, within L u ∧ (∃ x, u x≠0) ∧ ∀ q∈Q, q u=0 := by
  classical
  induction d : Q.length using Nat.strongRecOn generalizing L Q with
  | ind k rec =>
   cases Q with
   | nil =>
    obtain ⟨a,t⟩ := List.exists_mem_of_ne_nil L (by intro e;rw [e] at less;contradiction)
    refine ⟨fun x => if x=a then 1 else 0,?_,⟨a,by simp⟩,by simp⟩
    intro x m;exact if_neg (by intro h;exact m (h.symm ▸ t))
   | cons p Q =>
    have ih := rec Q.length (by simp at d;omega)
    have lp := all p List.mem_cons_self
    have lq (q) (m : q∈Q) := all q (List.mem_cons_of_mem p m)
    by_cases b : ∃ v, within L v ∧ p v≠0
    · obtain ⟨v,s,nz⟩ := b
      obtain ⟨a,g⟩ : ∃ a,v a≠0 := by
        apply Classical.byContradiction
        intro j
        have e : v=fun _ => 0 := funext fun a => Classical.byContradiction fun k => j ⟨a,k⟩
        apply nz
        have u := lp 0 0 v v
        simpa [e] using u
      have m : a∈L := Classical.byContradiction fun h => g (s _ h)
      let project (u : V → Int) := fun x => p v*u x - p u*v x
      let elim (q : Form V) : Form V := fun u => q (project u)
      have l (q) (t : q∈Q.map elim) : lin q := by
        obtain ⟨w,mw,rfl⟩ := List.mem_map.mp t
        intro c d u z
        have h : project (fun x => c*u x-d*z x) = fun x => c*project u x-d*project z x := by
          funext x;unfold project;rw [lp];grind
        unfold elim
        rw [h,lq w mw]
      obtain ⟨u,wu,⟨j,ne⟩,ok⟩ := ih (L.erase a) ((List.erase_sublist).nodup nd) (Q.map elim) l
        (by rw [List.length_map,List.length_erase_of_mem m];simp at less;omega) (by simp)
      refine ⟨project u,?_,?_,?_⟩
      · intro x z
        have e := wu x (fun k => z (List.mem_of_mem_erase k))
        simp [project,e,s _ z]
      · apply Classical.byContradiction
        intro bad
        have h (x) : project u x=0 := Classical.byContradiction fun k => bad ⟨x,k⟩
        have t := h a
        have e : a∉L.erase a := by
          have aa := (List.perm_cons_erase m).nodup_iff.mp nd
          exact (List.nodup_cons.mp aa).1
        have z : p u*v a=0 := by unfold project at t;rw [wu _ e,Int.mul_zero] at t;omega
        have q := (Int.mul_eq_zero.mp z).resolve_right g
        have jh := h j
        unfold project at jh
        rw [q,Int.zero_mul,Int.sub_zero] at jh
        exact ne ((Int.mul_eq_zero.mp jh).resolve_left nz)
      · intro q t
        rcases List.mem_cons.mp t with rfl|t
        · unfold project;rw [lp,Int.mul_comm];omega
        exact ok _ (List.mem_map_of_mem t)
    obtain ⟨u,s,g,k⟩ := ih L nd Q lq (by simp at less;omega) (by simp)
    refine ⟨u,s,g,?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact Classical.byContradiction fun ne => b ⟨u,s,ne⟩
    exact k q m

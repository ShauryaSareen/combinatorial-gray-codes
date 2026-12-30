import Alignment
import Gray
namespace Edits
open Alignment
open Alignment.S

inductive Side where | left | right
def F : Side → Nat → S → S
  | .left => L
  | .right => R

def run (f : Nat → S → S) (j : Nat) : W → S
  | [] => A
  | false::t => run f (j+1) t
  | true::t => f j (run f 0 t)

theorem run_gap (f : Nat → S → S) (j b : Nat) (t : W) :
    run f j (Z b ++ true :: t) = f (j+b) (run f 0 t) := by
  induction b generalizing j with
  | zero => rfl
  | succ b ih =>
    change run f (j+1) (Z b ++ true :: t) = _
    rw [ih,show j+1+b = j+(b+1) by omega]

theorem run_score (f : Nat → S → S) (bits : W) (b : Nat) (t : W) :
    run f 0 (bits.reverse ++ (Z b ++ true :: t)) = score f bits b (run f 0 t) := by
  induction bits generalizing b t with
  | nil => simpa [score] using run_gap f 0 b t
  | cons c bits ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases c
    · exact ih (b+1) t
    · rw [score]
      have e := ih 0 (Z b ++ true :: t)
      rw [run_gap,Nat.zero_add] at e
      exact e

inductive Phase where | start | wait | alt | done
  deriving DecidableEq
open Phase

def read (s : Side) (q : Phase) (w : W) : S :=
  match q with
  | start => run (F s) 0 w
  | wait => run (F s) 1 w
  | alt => F s 1 (run (F s) 0 w)
  | done => A

def child : Phase → Bool → Phase
  | start,false | alt,false => wait
  | start,true => start
  | wait,true => alt
  | _,_ => done

def edge (s : Side) : Phase → Bool → S → S
  | start,true => F s 0
  | alt,false => F s 1
  | _,_ => id

theorem run_long (s : Side) (n : Nat) (w : W) : run (F s) (n+2) w = A := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih (n+1)
    · cases s <;> rfl

theorem read_step (s : Side) (q : Phase) (b : Bool) (w : W) :
    read s q (b::w) = edge s q b (read s (child q b) w) := by
  have e (x : S) : F s 1 (F s 0 x) = A := by cases s <;> cases x <;> rfl
  cases q <;> cases b <;> first | rfl | exact run_long s 0 w | exact e _

def live : Phase → W → Prop
  | q, [] => q ≠ done
  | q, b::t => live (child q b) t

theorem dead (w : W) : ¬ live done w := by
  induction w with
  | nil => simp [live]
  | cons b w ih => cases b <;> exact ih

theorem stable (s : Side) (q : Phase) (w v : W) (e : ¬ live q w) :
    read s q (w++v) = read s q w := by
  induction w generalizing q with
  | nil =>
    simp [live] at e
    subst q
    rfl
  | cons b w ih =>
    rw [List.cons_append,read_step,read_step,ih _ e]

theorem hasZero (w : W) (e : ¬ live start w) : false ∈ w := by
  induction w with
  | nil => simp [live] at e
  | cons b w ih =>
    cases b
    · simp
    · exact List.mem_cons_of_mem _ (ih e)

-- Unnormalised invariant measures on the four phases.
def mass (s : Side) (q : Phase) (h : S → Nat) : Nat :=
  match q with
  | start => 2*h A+2*h B+h C
  | wait => 4*h A+h (F s 1 A)
  | alt => 3*h A+2*h (F s 1 A)
  | done => 5*h A

theorem mass_step (s : Side) (q : Phase) (h : S → Nat) :
    mass s (child q false) (fun x => h (edge s q false x)) +
    mass s (child q true) (fun x => h (edge s q true x)) = 2 * mass s q h := by
  cases s <;> cases q <;> simp [mass,edge,child,F,L,R] <;> omega

def rm (l : S) (g : S → S) (q : Phase) : Nat :=
  mass .right q (fun x => if G l (g x) then 1 else 0)
def lm (g : S → S) (q : Phase) : Nat :=
  mass .left q (fun x => rm (g x) id start)

theorem rootMass : lm id start = 10 := by rfl

theorem cost_split {u v w d i j a b c M : Nat}
    (hu : M*u ≤ a*2^d + M*i) (hv : M*v ≤ b*2^d + M*j) (e : a+b = 2*c) :
    M*(u+v+w) ≤ c*2^(d+1)+M*(i+j+w) := by
  have f : a*2^d + b*2^d = c*2^(d+1) := by
    rw [← Nat.add_mul,e,Nat.pow_succ,Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
  simp only [Nat.mul_add]
  omega
end Edits

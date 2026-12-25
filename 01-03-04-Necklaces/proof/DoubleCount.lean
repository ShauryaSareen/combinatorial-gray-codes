import Totals
import Projection

/-! Count each representative with its n shifts and regroup by fixed words.
The proof handles even lengths directly, without the odd-order Wheel structure. -/
namespace W1
open Classical
noncomputable section
variable {n q : Nat} (h : 0<n)
def sh (a : Nat) (i : Fin n) : Fin n := ⟨(a+i.val)%n,Nat.mod_lt _ h⟩
def rot (a : Nat) (w : W n) : W n := fun i => w (sh h a i)
def RR (x y : W n) := ∃ a, x=rot h a y

theorem sh_add (a b i) : sh h (a+b) i=sh h a (sh h b i) := by
  apply Fin.ext;simp [sh,Nat.add_mod_mod,Nat.add_assoc]
theorem sh_id (i) : sh h 0 i=i := by apply Fin.ext; simp [sh,Nat.mod_eq_of_lt i.isLt]
theorem sh_red (a i) : sh h (a%n) i=sh h a i := by apply Fin.ext; simp [sh,Nat.mod_add_mod]
theorem sh_inv (a i) : sh h (n-a%n) (sh h a i)=i := by
  rw [←sh_red h a,←sh_add,Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ h)),←sh_red h n,Nat.mod_self,sh_id]
theorem sh_inj (a) {i j} (t : sh h a i=sh h a j) : i=j := by
  rw [←sh_inv h a i,←sh_inv h a j,t]
theorem rot_add (a b x) : rot h a (rot h b x)=rot h (b+a) x := by
  funext i; simp [rot,sh_add]
theorem rot_red (a x) : rot h (a%n) x=rot h a x := by funext i;simp [rot,sh_red]
theorem rot_inv (a x) : rot h (n-a%n) (rot h a x)=x := by
  funext i;unfold rot;rw [←sh_add,Nat.add_comm,sh_add,sh_inv]
theorem RR.rev {x y} (t : RR h x y) : RR h y x := by
  obtain ⟨a,rfl⟩ := t
  exact ⟨_,(rot_inv h a y).symm⟩
theorem rot_wt (a x) : wt (rot h a x)=wt x := by
  let L := List.finRange n
  have d : (L.map (sh h a)).Nodup := List.pairwise_map.mpr ((nd n).imp (fun e g => e (sh_inj h a g)))
  have perm : (L.map (sh h a)).Perm L := by
    refine permND d (nd n) ?_
    intro j
    exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr
      ⟨sh h (n-a%n) j,List.mem_finRange _,by rw [←sh_add,Nat.add_comm,sh_add,sh_inv]⟩⟩
  have s : ∀ u v : List (Fin n), u.Perm v → (u.map x).sum=(v.map x).sum := by
    intro u v e
    induction e with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ i j => exact i.trans j
  simpa [L,wt,rot,Function.comp_def] using s _ _ perm

include h in
theorem shiftSum (b) (f : Nat → Int) :
    T (List.range n) f=T (List.range n) (fun a => f ((b+a)%n)) := by
  apply T_map List.nodup_range List.nodup_range (fun a => (b+a)%n)
  · intro i a j c e
    have r := sh_inj h b (i:=⟨i,List.mem_range.mp a⟩) (j:=⟨j,List.mem_range.mp c⟩) (Fin.ext e)
    exact congrArg Fin.val r
  intro j
  constructor
  · intro t
    let k : Fin n := ⟨j,List.mem_range.mp t⟩
    exact ⟨_,List.mem_range.mpr (sh h (n-b%n) k).isLt,
      congrArg Fin.val (show sh h b (sh h (n-b%n) k)=k by rw [←sh_add,Nat.add_comm,sh_add,sh_inv])⟩
  rintro ⟨i,_,rfl⟩
  exact List.mem_range.mpr (Nat.mod_lt _ h)

structure AllWords (n q : Nat) where
  words : List (W n)
  uniq : words.Nodup
  mem : ∀ x, x∈words ↔ V n q x

variable {h}
def signed (x : W n) := sign (wt x)
def OneEach (h : 0<n) (q : Nat) (l : List (W n)) :=
  (∀ x∈l, V n q x) ∧ l.Pairwise (fun x y => ¬ RR h x y) ∧ (∀ x, V n q x → ∃ y∈l, RR h x y)

theorem allWords {l} (g : OneEach h q l) : Nonempty (AllWords n q) := by
  let f := fun y => (List.range n).map (fun a => rot h a y)
  obtain ⟨s,d,e⟩ := thin (l.flatMap f)
  refine ⟨s,d,?_⟩
  intro x;rw [e,List.mem_flatMap]
  constructor
  · rintro ⟨y,m,t⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
    exact fun i => ⟨(g.1 _ m (sh h a i)).1,fun _ => trivial⟩
  intro v
  obtain ⟨y,m,a,rfl⟩ := g.2.2 x v
  exact ⟨_,m,List.mem_map.mpr ⟨a%n,List.mem_range.mpr (Nat.mod_lt _ h),rot_red h _ _⟩⟩

theorem clash {x y : W n} {l : List (W n)} (p : l.Pairwise (fun x y => ¬RR h x y))
    (a : x∈l) (b : y∈l) (e : RR h x y) : x=y := by
  induction l with
  | nil => simp at a
  | cons z l ih =>
    obtain ⟨t,q⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|bb
    · rfl
    · exact (t _ bb e).elim
    · exact (t _ aa (RR.rev _ e)).elim
    exact ih q aa bb

def contrib (h : 0<n) (D : AllWords n q) (k : Nat) :=
    T D.words (fun x => if rot h k x=x then signed x else 0)

theorem doubleCount (D : AllWords n q) {l} (g : OneEach h q l) :
    T (List.range n) (contrib h D)=(n:Int)*T l signed := by
  let r := List.range n
  let F := fun (x y : W n) (k : Nat) => if rot h k y=x then signed x else 0
  have d : l.Nodup := g.2.1.imp (fun t e => t ⟨0,by rw [e];funext i;simp [rot,sh_id]⟩)
  have count : ∀ x∈D.words, T r (fun k => F x x k)=T l (fun y => T r (F x y)) := by
    intro x mx
    obtain ⟨y,m,b,rfl⟩ := g.2.2 x ((D.mem _).mp mx)
    rw [T_solo d m]
    · rw [shiftSum h b (F _ y)]
      apply T_congr
      intro k _
      simp only [F,rot_red,rot_add h k b]
    intro z mz ne
    have zero : ∀ k, F (rot h b y) z k=0 := by
      intro k
      unfold F
      split
      · rename_i e
        apply False.elim; apply ne; apply clash g.2.1 mz m
        exact ⟨b+(n-k%n),by rw [←rot_add,←e,rot_inv]⟩
      rfl
    rw [T_congr (g:=fun _ => 0) (fun k _ => zero k),T_const];simp
  have each : ∀ y∈l, ∀ k, T D.words (fun x => F x y k)=signed y := by
    intro y my k
    have m : rot h k y∈D.words := (D.mem _).mpr (fun i => ⟨(g.1 _ my (sh h k i)).1,fun _ => trivial⟩)
    rw [T_solo D.uniq m]
    · simp [F,signed,rot_wt]
    intro z _ ne
    simp [F,Ne.symm ne]
  calc
    _ = T D.words (fun x => T r (fun k => F x x k)) :=
        T_swap r D.words (fun k x => F x x k)
    _ = T D.words (fun x => T l (fun y => T r (F x y))) := T_congr count
    _ = T l (fun y => T D.words (fun x => T r (F x y))) :=
        T_swap D.words l (fun x y => T r (F x y))
    _ = T l (fun y => (n:Int)*signed y) := by
      apply T_congr
      intro y my
      rw [T_swap D.words r (fun x k => F x y k),T_congr (g:=fun _ => signed y) (fun k _ => each _ my k),T_const]
      simp [r]
    _ = _ := T_mul _ _ _
end
end W1

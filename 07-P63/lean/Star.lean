import Lift
namespace Star
open StarLift
variable {m d : Nat}
abbrev Slot (m : Nat) := Option (Fin m)
structure Board (m : Nat) where
  atPos : Slot m → Slot m
  inj : ∀ a b, atPos a = atPos b → a = b
  onto : ∀ b, ∃ a, atPos a = b

def swap (i : Fin m) : Slot m → Slot m
| none => some i
| some k => if k = i then none else some k

def Edge (x y : Board m) (i : Fin m) := ∀ a, y.atPos (swap i a) = x.atPos a

def rot (j i : Fin m) : Fin m :=
  if h : i.val+j.val < m then ⟨i.val+j.val,h⟩ else ⟨i.val+j.val-m,by omega⟩

theorem cancel (j i k : Fin m) (h : rot j i = rot j k) : i = k := by
  unfold rot at h
  split at h <;> split at h <;> simp only [Fin.ext_iff] at * <;> omega

theorem full (a b : Fin m) : ∃ j, rot j a = b ∧ ∀ t, rot t a = b → t = j := by
  let j : Fin m := if h : a.val ≤ b.val then ⟨b.val-a.val,by omega⟩ else ⟨m+b.val-a.val,by omega⟩
  refine ⟨j,?_,?_⟩
  · unfold j rot
    split <;> dsimp only <;> split <;> simp only [Fin.ext_iff] at * <;> omega
  · intro t h
    unfold rot at h
    unfold j
    split at h <;> split <;> simp only [Fin.ext_iff] at * <;> omega

def push (j : Fin m) := Option.map (rot j)
theorem pinj (j : Fin m) (a b : Slot m) (h : push j a = push j b) : a = b := by
  cases a <;> cases b <;> simp [push] at *
  exact cancel _ _ _ h

theorem pfull (j : Fin m) (a : Slot m) : ∃ b, push j b = a := by
  cases a with
  | none => exact ⟨none,rfl⟩
  | some a =>
    obtain ⟨b,h,_⟩ := full j a
    exact ⟨some b,congrArg some (by rw [← h]; unfold rot; split <;> split <;> simp only [Fin.ext_iff] at * <;> omega)⟩

theorem commute (j i : Fin m) (a : Slot m) :
    swap (rot j i) (push j a) = push j (swap i a) := by
  cases a with
  | none => rfl
  | some k =>
    by_cases h : k = i
    · simp [push, swap,h]
    · simp [push,swap,h,show rot j k ≠ rot j i from fun e => h (cancel _ _ _ e)]

structure Twist (m : Nat) [NeZero m] where
  lab : Fin m → Board m
  step : ∀ j a, (lab j).atPos ((lab (next 0)).atPos a) = (lab (next j)).atPos a
  markers : ∃ a b, a ≠ b ∧ ∀ j, (lab j).atPos a = a ∧ (lab j).atPos b = b

noncomputable def pull (j : Fin m) (a : Slot m) := Classical.choose (pfull j a)
theorem right (j : Fin m) (a : Slot m) : push j (pull j a) = a :=
  Classical.choose_spec (pfull j a)
theorem left (j : Fin m) (a : Slot m) : pull j (push j a) = a :=
  pinj j _ _ (right j _)

variable [NeZero m]
noncomputable def act (T : Twist m) (j : Fin m) (x : Board m) : Board m where
  atPos a := (T.lab j).atPos (x.atPos (pull j a))
  inj a b h := by
    have e := x.inj _ _ ((T.lab j).inj _ _ h)
    exact (right j a).symm.trans ((congrArg (push j) e).trans (right j b))
  onto b := by
    obtain ⟨a,ha⟩ := (T.lab j).onto b
    obtain ⟨c,hc⟩ := x.onto a
    exact ⟨push j c, by rw [left,hc,ha]⟩

theorem evalPush (T : Twist m) (j : Fin m) (x : Board m) (a : Slot m) :
    (act T j x).atPos (push j a) = (T.lab j).atPos (x.atPos a) := by
  simp [act,left]

theorem auto (T : Twist m) (j : Fin m) (x y : Board m) (i : Fin m) (h : Edge x y i) :
    Edge (act T j x) (act T j y) (rot j i) := by
  intro a
  obtain ⟨b,rfl⟩ := pfull j a
  rw [commute,evalPush,evalPush,h]

theorem free (T : Twist m) (x : Board m) (j l : Fin m) (h : act T j x = act T l x) : j = l := by
  obtain ⟨a,b,ne,fix⟩ := T.markers
  obtain ⟨u,hu⟩ := x.onto a
  obtain ⟨v,hv⟩ := x.onto b
  have marker (i : Fin m) (f : ∀ t, (T.lab t).atPos (x.atPos (some i)) = x.atPos (some i)) : j = l := by
    have e : push j (some i) = push l (some i) := by
      apply (act T l x).inj
      conv => lhs; rw [← h]
      rw [evalPush,evalPush,f,f]
    obtain ⟨_,_,uniq⟩ := full i (rot l i)
    exact (uniq j (Option.some.inj e)).trans (uniq l rfl).symm
  cases u with
  | some i => exact marker i (by intro t; rw [hu,(fix t).1])
  | none =>
    cases v with
    | some i => exact marker i (by intro t; rw [hv,(fix t).2])
    | none => exact False.elim (ne (hu.symm.trans hv))

theorem stepRot (j i : Fin m) : rot j (rot (next 0) i) = rot (next j) i := by
  have hm := NeZero.ne m
  have h (a b : Fin m) : (rot a b).val = if b.val+a.val < m then b.val+a.val else b.val+a.val-m := by
    unfold rot; split <;> simp_all
  have hn (a : Fin m) : (next a).val = if a.val+1 < m then a.val+1 else 0 := by
    unfold next; split <;> simp_all
  apply Fin.ext
  simp only [h,hn,Fin.val_zero]
  repeat' first | omega | split

theorem shift (T : Twist m) (j : Fin m) (x : Board m) :
    act T j (act T (next 0) x) = act T (next j) x := by
  have extB (x y : Board m) (e : ∀ a, x.atPos a = y.atPos a) : x = y := by
    cases x; cases y; congr; exact funext e
  apply extB
  intro a
  obtain ⟨b,rfl⟩ := pfull (next j) a
  have eq : push (next j) b = push j (push (next 0) b) := by
    cases b <;> simp [push,stepRot]
  rw [evalPush,eq,evalPush,evalPush,T.step]

variable [NeZero d]
theorem starLift (T : Twist m) (p : Fin d → Board m) (c : Fin d → Fin m)
    (cover : ∀ v, ∃ i j, act T j (p i) = v)
    (different : ∀ i k j l, act T j (p i) = act T l (p k) → i = k)
    (path : ∀ i, Edge (p i) (if i.val+1<d then p (next i)
          else act T (next 0) (p 0)) (c i)) :
    Balanced Edge (fun z : Fin m × Fin d => act T z.1 (p z.2))
      (fun z => rot z.1 (c z.2)) :=
  cyclicLift Edge (act T) rot p c cover different (free T) full (shift T) (auto T) path
#print axioms starLift
end Star
